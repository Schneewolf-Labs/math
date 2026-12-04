import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c319M : Machine 4 := unpackMachine4 4283847287
noncomputable def c319tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c703130c700c00030000030031
noncomputable def c319tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbcf203cb0f233c83f2
noncomputable def c319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c319tll c319tlr
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f300cc0f333fffecff8ffef3f80fec3f8cfe0ff8003
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c319t⟩
theorem c319tll_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tll.values = true := by
  decide +kernel
theorem c319tlr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tlr.values = true := by
  decide +kernel
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c319tll c319tlr (by decide +kernel) c319tll_closed c319tlr_closed
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 4287047287
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c8cc32030c400310c0c43c3133030cf0030030cc0000000c00003c00cf0c
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0f03f03c3cfc0c03c3ccf0f0c03cf00f0003003c800fecc00f0f03
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 2) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 2) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 4226255327
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030000d
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 2) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 4226263327
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030000d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 2) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 4226271327
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c300f300c800f20c00c003100034000c000003000300300032
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 2) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 4226279327
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00f20000f3003000c4000d00000300030030c032
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 2) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 4226295327
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030000d
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 2) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 4226303327
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030000d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 2) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 4226311327
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c300f300c800f20c00c003100034000c000003000300300032
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 2) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 4226319327
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00f20000f3003000c4000d00000300030030c032
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 4226335327
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030003d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 2) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 4226351327
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0030c03c00f2300c83032cc00c300c000c4000c00000300030030003d
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 4226359327
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03cc032003c8300330030003100000300000030003d
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 4226375327
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x331000f4c00c0f3033cc0000c430c0cc3033000000003000003000cc0
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc00c300fcc03cc0f2033c8c03200cf4c33d003c8ccf2
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 4226391327
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c003100000300030030003d
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 2) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 4226399327
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf4c30c000c40c3100c00c00c0000030000f000cc0c
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c00c3cc30c300fcc00f3c03330c8c332003cb3303
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 4229447347
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c7c31c0c8031000000cc033031
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff338c03303f0ce33cbcf20338cce
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 4235847347
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbc3100cb03200c7031000000cc030c31
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcce300cc0f033b0cef3c800ec038cce
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 4239047347
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbc3100cb03200c7031000000cc030c31
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00fc03cc0f333bccef3c80cec338c03
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 4245447347
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c83031030c43c3133030c30c000000300300300031
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccc0f30c30c03f300330cc800f20033b3c03
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 2) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 4248647347
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303c83331cccc4c0320c0c7303100000c00c000c40331
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f03338ccce333c800ce3033b3003
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 2) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 2) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 4251847347
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c83031030c43c3100c30c30c00000c00c330300031
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c30c3cc30c300fcc00f3c0330cc800f20033b3303
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 4255047347
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c830310f0c4c03233030c30c000000c00300300031
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccc0f30c30c03f3c03003c800cecc00c0303
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 4271047347
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230c7c31c0c8031000000cc033031
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3f8c03303f0fe33cbcf203f8cfe
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 4280647347
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c80ff10ffc4c0320c0c403f100000c00c000c433f1
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc00c300f0cf3c0ffe003f8c0fe30ff8cffe
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 2) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 2) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 4283847347
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcbcf2c3c8cf20fcb03230c7c3100c4000003300cc0c40f2
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc03303cccf3ff83fecff8cfe03fb0fef3fbffe
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 4287047347
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c83031030c43c3133030cf0c000000f00300300031
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c03c3ccf0c300fcc00f3c0333cc800f2003fb3f03
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 4239047367
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00c300f000380003cc00cc0320c0c8300c00000c00c000c400f2
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 4245447367
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c00f20003b3003000c4c03200000c00c0c0303032
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 4248647367
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c00f20003b3003000c4c03200000c00c0c0303032
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 4255047367
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00c300f000380003cc00cc0320c0c8300c00000c00c000c400f2
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 2) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 4280647367
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf200fc8c03203fc43ff10c0c800f10c3c4300c00000c00c000c433f1
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c300fcc00cf0030c33cc3fe03ff8c0fe000f8c03e00ff8cffe
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 4287047367
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc320f0c8c032000c40c310c0c8cc0c0f030c00c0000003000c030c30c
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0f3cc0c00c3cc30f3c033f00f3003003c8003e3c00f3303
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 4226247387
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00030c00f3003000c4c03200000000c3003000f2
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 4226255427
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303ccf203cb0f2f3cb00dc0c400dc0f0000300003c00c7032
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 4226295427
noncomputable def c354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03cc00d300c800f2300f00031000003000cc000000d
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c354t⟩
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  decide +kernel
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 4226319427
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00c300f0000cc032003c8300300034c03c000c73000000003000000f0c00d
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 4226375427
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331300f73cc0300f00031cc3000cc00000330000c3003cc0
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30030c03f300f303c80cf230cf4c032003c8ccf2
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 4226391427
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303ccf203cb0f2f3cb03dc0c403dc0f0000300003c00c7032
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 4226399427
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f40031030c4033c300f0cc3c30cf03cc00c30330c000c000000cc0033c00ccc033cc0
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f3cc30c03c0cc30c30f30c30f30f3c03003cb3003330c8033d30cf4c03230ccb3303
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52285) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52285) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 4248647447
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cb3331300c800f2cc0c4033100000c03c000c43331
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3cccce333c8c0ce0333b3003
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 4255047447
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0c4cf3c000c73031030f0cc3c000000c00300f0c33c
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc32ccfc73ff1300cb30f1cccc43f31cfcc73cf1
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0ccfcecc00f3c0303338ccce33cc800f230338c3ce
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccf0f3fc30c03f30c3ccc0c3f03cfc0f3cc3
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 4280647447
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf203fc43ff1300cb303100000c03c000c433f1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c300f0cf3ccffe303f8c3fe03ffb3003
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 4287047447
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c83ff1cffc433f1cf0c73f31ccfc7303133cf00031330f0000003c00c03c03cf00c31
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf03f3fc30c03c0fc30cf0f33c30ff0f3c0333ffb3003333f8cf32003c8c0fe03ffb3f03
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 4226255527
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b0b0115568835c0022b9000b01155683c2c04555a3b068115d38000000004000780008ab43c1a04574e00038115d40
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4538201e08aaa764fd822aa9d9ef608aaa767bd822bab3500008aeac7407822bab353f608aeacd400022aa9d9
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bded553ec2000f554fb0807ed553ec23f7b554fb08fd801156aa01e00001a2a0d70000ca201e00455aabbd801156aa
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xec1a0021d5fbdea2aa84f3c1a0021d5c07ea2aa84f6bb2000100c0038002817000e8aaa13cfdea2aa84f
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032536982531) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89469826) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x115455400200010000), (unpackWindows 11 3 5 0x1def4fde80fdef607ec007841aeec1a78340038000), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032536982531) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89469826) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 4226271527
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c00310000030c0300f0030d
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 4226279527
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30d300c8c33c000c40c310f300c03c0000003000c300cc3c
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f30c30330f3cc3cf00f330330cc800f2cc00c00c3
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 4226295527
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c33c000c4030d0f300c03c000000c000c300cc3c
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c0330cc800f2cc00f3303
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 4226303527
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80031030c4030d300f0cc3c0000030c00f300c33c
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c0330cc800f2cc00f3303
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 4226319527
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c8003100c34c032300f0cc3c0000030c00f300c33c
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcc30f3cc30c03f3c03003cb30030300f3303
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 4226335527
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c00310000030c0300f0033d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 4226351527
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf4003100cf4333dfc300c03c0000030c03c303c03c
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f30030c03cf00f0c3c8f0f2300cbc032003cbf0f2
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 4226359527
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d30cf4003100cf0c33c00cc43cc0cf30330c00000030c003300c03c
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0f30f3cc3cc03f30030c30c0cf2003c8c0f2333cb30c3
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 4226375527
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf4c03c000c40331033003cc00000030c0cc3033cc0
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f033c8ccf2300c800f2303cb3003
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 4226391527
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20b60000ba200013c54e08077000058adee089e2ab40782278aad3ee089e2ab4000004538200000008a040038113c3882d80022770f058113c300000000040007700089acdc16044f0c00002278a9d
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bda27885701f689e215cfbda278857dc16002193c00380027173c16002193c003a2788573b96000100cfb801135e2dee0044d78b7bdcf15dc201f73c57708fbdcf15dc201e0044d7896cb8000403
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022451138) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2278022600200010000), (unpackWindows 12 3 5 0xdef67dec07def703ee003c0077416cdc16782c0038000), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022451138) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 4226399527
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d300c8c33c000c40c310f300c03c0000003000c300cc3c
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c0cc3cf30c300fcf00f330330cc800f2cc00f30c3
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 4229447547
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc000003cc0f30fc
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23fc7ff1c0c83f1c3c4cf1f3c73f1
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c375tll c375tlr
noncomputable def c375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ceffcb00ec33b3f233cbcf20fc8ff2
noncomputable def c375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3f3bfce300fc0f
noncomputable def c375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c375trl c375trr
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375trl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trl.values = true := by
  decide +kernel
theorem c375trr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375trr.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c375trl c375trr (by decide +kernel) c375trl_closed c375trr_closed
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 4235847547
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c80f200cb032c3c8cf103c70f100c400000f303cc0c7cf1
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300cfceff38c0f0f380cec33800e3fcbff2c03b3ce
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 4239047547
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1c0f0031000300000f3031
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf20fcb3f203cb0f2f3c4032c0c8cf2
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff383cecf38fcec338cce003b00e033bcce
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cc0f300c00fc03fc0f
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 4245447547
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c80c310c3c43cf1330f0cf3c000000f00300f00031
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcfc0f33c30c03f300333cc800f200f3b3c03
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 2) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 2) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 4248647547
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcccc40f3100cc43c31cf0c433310c0c4cf3c000c4cc3c00000c03c30cf33031
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf2333c800f230cc8cf32303cb3cf1300cb30f1cfcc430f10f3c4cc32
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c03ccc0cc3ce3333803cecc00c00ce30338c30e30038cc0e33c380cce
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cfcf33c3f0f0cc3f330fcfc3f300f0f03f33c3cc30f3cc30c03f3c0f
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 4255047547
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c830f10f3c4c032330f0cf3c000000c00300f00031
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcfc0f33c30c03f3c03003c803cecc00c0f03
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 4271047547
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203cbcf1c0cb0f2c3c703103c703c000003c00c4cf1
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffff8c03f03c3fecffbff2cfc8ff2c0f8ffe
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 4280647547
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf203fc43ff1300c830f100000c03c000c433f1
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc00c300f0cf3c0ffe303f803fe30ff8cffe
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 4283847547
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f233cbcf203cbcf1c0cb0f2c3c703103c703c000003c00c4cf1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03cc03303cccf3ff83fecffb03e3fcbff2c3fbffe
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 4287047547
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c80c310c3c43cf1330f0cf3c000000f00300f00031
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c0fc3cff0c300fcf00f3f03003c803fecc00f33c3
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 4226247567
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f031c0cb03c000003c00c40f2
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 4226247587
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3230cc80031030c4c032330f0033c000000300300f0c33c
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c3cc3cf30c300f0c30f30c3cc00f3c03ccc0c0cc3
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 2) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 2) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 4290255207
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f00dc0cb031000003100340f2
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 4290279207
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f000ccf2f3c8c0303cb00dc0cb031000003100370f2
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 4290295207
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f300c800f2cc00c000d000003000000c4c00d
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 4309503207
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c00d33034c30d0c0c40c31000000300000c43c31
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccc0f30c30c03f300330cc800f20033b3c03
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 4341503207
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc310f0c400310c0c7303100f0033c00000030c0cc30333c0
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8cf0d300c8cc3200c34c30d03cc4c00d330340f0d
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00c00fe303fb300330fc8c03e003c8c0f2033c8cc3e
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33f3c0f0cc3c3f0f0c03f300fcfc0f30c3ccf0c3c0f
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209667) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3c3f0cc00), (unpackWindows 4 3 2 0xcc3300), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209667) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 4293511207
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c00f20003b30030c034c032000000031300343032
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 4309511207
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030c03c00f20003b30030c034c032000000031300343032
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 4341511207
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300d03034000d30034300dcc30000310000000c00c3000331
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c83032cc0c80c3230c3400320f0373c0d00c34c032
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c394tll c394tlr
noncomputable def c394trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0030f00cc03e0c00f3003303c80cf2cf0c8c332003c8003e
noncomputable def c394trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f300f0f03f3c0f3cc0f30c33f00c3303ccc0c300f
noncomputable def c394tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211971) c394trl c394trr
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0xcc3300), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394trl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trl.values = true := by
  decide +kernel
theorem c394trr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394trr.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211971) c394trl c394trr (by decide +kernel) c394trl_closed c394trr_closed
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 4290319207
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c00030c00f300330034c0320000000310003400f2
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 2) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 4309543207
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccc40c31cf0c433310fc0000310000003000cc033031
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d300f40c3d330f733f1cfcc730f1cf3c73ff1
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f380cce33338c3ce33cc800f2300c8cc3230cc8c0ce
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fccf0f3fc30c03f30c3cf00f3303cfc0f3cc3
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 4341543207
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3103f003fc0cff0033c00000030c0cc30333c0
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33d0ffc73ff1300f433f103cc430f1cc3c733f1
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fe30fc8cff2300f800f203cf4cf3d300c80cf2
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0fc3f30cfccf3f300330ff80ffe33ff8300f
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 4290375207
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf4003100cc4c03d033003cc00000030c0cc3033cc0
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f033c8ccf2300c800f2303cb3003
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 4309583207
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c8c03d330f4cf3d030c430f1000000f00000c43cf1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fcfc0f33c30c03f300333cc800f200f3b3c03
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 4341583207
noncomputable def c400tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc40f3103f003fc0cff033cc00cf0330c00000030c00f30333c0
noncomputable def c400tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f203cf4cf3d300c8c03d00cf43cf1cc3c40cf1cf3c4c33d
noncomputable def c400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c400tll c400tlr
noncomputable def c400trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ff8cffe303f8ccfe00ff8c03e30cf8c3f2333c803f233fc8cf3e
noncomputable def c400trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf3f3fcfcc33c3ccfcf33c3f0fcfc3c330f0c03f300fccc3c30cf
noncomputable def c400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c400trl c400trr
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c400t⟩
theorem c400tll_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tll.values = true := by
  decide +kernel
theorem c400tlr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tlr.values = true := by
  decide +kernel
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c400tll c400tlr (by decide +kernel) c400tll_closed c400tlr_closed
theorem c400trl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trl.values = true := by
  decide +kernel
theorem c400trr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400trr.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c400trl c400trr (by decide +kernel) c400trl_closed c400trr_closed
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 4290391207
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f03dc0cb031000003100f40f2
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 4290399207
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c8c032003c8c0f2300f4033d00000003100cc4c33d
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f0330c3cc3cc00c30c3cc30f3cc3
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 4357447207
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f00ef3c800e300c0f2c3cb0310000031c0c8cf2
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 4373455207
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c000d000003000000c4c032
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 4373463207
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c000d000003000000c4c032
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 4373471207
noncomputable def c406t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c300f00038c00e0c00c0032300c800310000030000003400f2
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c406t⟩
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  decide +kernel
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 4373479207
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03c000300038c00e0c00c0032300c800310000030000003400f2
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 4373495207
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c000d000003000000c4c032
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 4373503207
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c000d000003000000c4c032
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 4373511207
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00c300f00038c00e0c00c0032300c800310000030000003400f2
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 4373519207
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030c03c000300038c00e0c00c0032300c800310000030000003400f2
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 4373535207
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c003d000003000000c4c032
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 4373543207
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032330c80c310f0c4003d00c0000310000030000f0003031
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03f3c03ccc0f30c330c3800ce003c8c00e3303b3003
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 4373559207
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03c000e300383003000f4c032000003000000c400f2
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 4373575207
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d300f400310f3033cc000cc430c0cc3033000000003000003000cc0
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330fcc00c300fcc03c0cf2333c800f230cf4c032303c8c00e
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 4373583207
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c30cf00fc8c00ecc00c003d300c80031000003000003c400f2
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 2) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 4373591207
noncomputable def c417t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c00ecc00c003d000003000000c4c032
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c417t⟩
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  decide +kernel
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 4373599207
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc332003c8c032330c803320f000003100000300003000003d
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f0f03c00c30c30f30c3cc00f3c0333038030e30c3b3303
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 4376647207
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f2033cb3331300c800f2cc0c403310000000310c0c43331
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc3c300fcc03c330f03338ccce3003800ce3033b3003
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 4389455207
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303c03e33cbcf2c0f80f2c037032c0c4000300003100370f2
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 4389495207
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03cc032003c8c03e000c4000d000003000cc000c00d
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 2) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 4389575207
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d00cf73cc0000c40331cc3000cc00000330000c3003cc0
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f30030c03f300f033c8ccf2300c800f2303c8c03e
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 2) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 2) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 4389591207
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc03303c03e33cbcf2c0f80f2c0f7032c0c4000300003100f70f2
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 4389599207
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf703100f703d3303cc00000c003c00031
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbf3203cb0f20ccb3323cf7f3dc0c8f32
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cc033c0c0c3ccf8f3e00fb03e0cfbf3e
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cf0ff30cc0ff03ff0f
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 4405455207
noncomputable def c425tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22ba91d3ba404555a3ae9011556800000008a07ae68115d58000000004000038115d383b9a04575600090115568
noncomputable def c425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77000068aef5c8aaa324000004538200015544e0807722aa8c93f5c8aea4d7bd722ba93500008aaa324fd722aa8c9
noncomputable def c425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31980235061) c425tll c425tlr
noncomputable def c425trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cdb0008ae601fb5547ae8fded551ebaef7b5547ae80770008ab601dc0455aa8fd701156aaef5c0455aa8003d551eba
noncomputable def c425trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xeb9a0022d5fbdea2aa7473b9a0022d5c07ea2aa7476db2000100c0038002717000e8aa9d1cfdea2aa747
noncomputable def c425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023947047939) c425trl c425trr
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982932716706) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x115455400200010000), (unpackWindows 11 3 5 0x1def4fde80fd736ddeb8fd700eeeb9a77340038000), c425t⟩
theorem c425tll_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tll.values = true := by
  decide +kernel
theorem c425tlr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tlr.values = true := by
  decide +kernel
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31980235061) c425tll c425tlr (by decide +kernel) c425tll_closed c425tlr_closed
theorem c425trl_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trl.values = true := by
  decide +kernel
theorem c425trr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425trr.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 2) c425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023947047939) c425trl c425trr (by decide +kernel) c425trl_closed c425trr_closed
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 2) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982932716706) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 4405463207
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c30cf00fc8c03ecc00c030d300c800310000030c0003c400f2
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 4405471207
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003c8c03ecc00c030d0000030c0000c4c032
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 4405479207
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c800f2303c8033230c34c03230cc80331cf30000310330000000c30330c00f300030d
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3f300f0cc3f3cc3c330c3cc30c03f30c3c030c30c3cc00cc03e00cf8c33e0030c0cc3
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 2) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 2) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
