import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c160M : Machine 4 := unpackMachine4 126735587
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330340f203f8031000300003f0c31
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 190735227
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0cd03c80fe00c4c3100030000030c0d
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 190735247
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0cd03c80fe00c4c3100030000030c0d
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 190735267
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c0cd00c80f200c4c3100030000030c0d
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 190735287
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f0c0cd03c80fe00c4c3100030000030c0d
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 190735327
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0cd03c80fe00c4c3100030000030c0d
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 190735347
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0cd03c80fe00c4c3100030000030c0d
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 190735367
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0f0c0cd00c80f200c4c3100030000030c0d
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 190735387
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f0c0cd03c80fe00c4c3100030000030c0d
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 190735427
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83c330340cd03c803130c4c00000300000f000d
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 190735447
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0cd03c80fe00c4c31000300000f0c0d
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 190735527
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc403c0cf00c00003000cc030c0
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8f0d0cc4f3130340cd
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 190735547
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf1cff003130c40fcc3f003c0003000c0f03fc
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0f0c0f20fc80fe33343cd3fc4c0d0334fcd
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 1) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 190735567
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c0cd03c80fe00c4c31000300000f0c0d
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 190735587
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c303340f203f8c31003403c000300000c4c0d
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 254735207
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f8c31000300000c4c0d
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 2878735207
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f203f83c330c400d000300000c4c0d
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 4158735207
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c0c300f80fe0f0cc0d00c8031000300030c40f2
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 7998735207
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf03c8c0d3c340fe30c70c000c43000003000cc00f31
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 9278735207
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0cf03c8c0d3c340fe0cc403130c73000003000c300f31
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 15678735207
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80fe0f0cc31000300000c4c0d
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 16958735207
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f83c330c4c0d000300000c40f2
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 20798735207
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c70c00003000cc003c0
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fc0f23cc4c0d3c340fe
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 446735207
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c33c34f3130340f200c70c0cf003000003000cc00c31
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 510735207
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83c33c34f3130340f230c73c000c73000003000c300331
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 574735207
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff83c30cc80f203f8cf13fc4031000300030c4c0d
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 638735207
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3000c30303c8c0d3c340fe30c73c000c73000003000c300f31
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 766735267
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300df00c800310c0c73031fc03030cc00000c0003c033f0cc
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfcff0f300fccf3f3f03f830f3300fbc03e003f8f0f3
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 766735327
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f83f33c34f3130340f200c430c33333000003000c300c31
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 766735347
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0f203f830d3cc4c0d3c34c3133300310300000c003300c300331
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 766735367
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313c30ccc00c70c00003000cc00c0c
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe03cc03e3034f0d03c833e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 766735527
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffccf00cfc0ff30c00003000cc003c0
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f203f8c0d30c43313cc4f0d
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 766735547
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c43fccff0ffc03f30fc0003000c0f0cfc
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fcc0f20fc80fe33343cd0fc4ff13034fcd
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 766735567
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe0fccc0d03c80fe3ff0031000300033f0c31
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 830735247
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc334f0cdcc0c4300dcc0340031c00c4c00c00000c000f00303031
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcc03f30cfcf33f3003f8c0fe003c8c0f2f03cbc0fe
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 830735267
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300323c337f0cd0c334300dcc03730cd0c0c40031c00c4c00c00000c000f00333031
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f3ccfccf3f3f0fcf03f330fcc33f3f03fb00fe303fbc0f2c03c8c0f2003f803f3
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 830735287
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23c337f0cd0c334300dcc03730cd0c0c40031c00c4c00c00000c000f00333031
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f3ccfccf3f3f0fcf03f330fcc33f3c00ccc0fef03f800fe303cbc0f2c03f803f3
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 830735327
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83f33034ccd03c803130c4c000003000c03000d
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 830735347
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccccd03c80fe00c4c310003000c030c0d
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 830735447
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0c0c730310c037c03c00000c000300f00031
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f300fcc33f33cfccc0fefc33400f2003fbc0fe
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 830735527
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31330303cccf00c00003000cc030c0
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333340f203f830d0cc4f313034f0d
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 830735547
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0fe0ff8fcd3034ccd03c8cf100c4c31c3f0000c00303ccff0ff1
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 6014735207
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf00cc0fe33f83f330cbc313034031000300030c40f2
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 8574735207
noncomputable def c203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c730000030000c030c0
noncomputable def c203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe0fcc0fe3034f0d03c8cfe
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tl.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 1) c203tr.values = true := by
  decide +kernel
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 9854735207
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c70c00003000cc033c0
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cffe0fcc0fe3034f0d03c8cfe
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 18814735207
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3037c3203c8c31000300000c7c31
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff3fbc330fcccff
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 21374735207
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x331cf0003130c70c00003000cc003c0
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe0fcc0fe3034f0d03c8cfe
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 4798735207
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfef3cb03ec3cb03203c8cf23034c31f0c40310003000c0c7c0d
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fc0f333c3cf3fcc3f3cfcccf333fbcfef3cfff3
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 9918735207
noncomputable def c208t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0fe0fccf0d303430d03c833100c4c310300000c003300c300f31
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  decide +kernel
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 17598735207
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ffc3e03f83f330c4c0d000300000c40f2
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 23998735207
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffc0fe0ff83f330c4c0d000300000c40f2
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1086735207
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f303c80fe30343313cc4f0d00c43c0cf033000003000c300c31
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1150735227
noncomputable def c212tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x352e0157d6497357cc65729cd5f3195c9734002a5739a946f9e44e3e91be79129cd000a95ce6a4abe79139a90000528e3e800014a007a2af9e240000000040007a000050801e91be78938fa2af9e44
noncomputable def c212tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x25cd5f316c997340029b269cd000a6c9971f7cc68d65c7800aa35a71e002a8d69c7df31a35000e000a854000000228100017ca4a04f4e6637d647d38055f59352e6637d647d3998df590003df29a15
noncomputable def c212tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1051731524964) c212tll c212tlr
noncomputable def c212trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf4e6637cbe7d38055f2fb52e6637cbed4b8055f2f80000157c9e000198df278f4e0157cbe00000114e0a5c7df31bd1a71f7cc6f469c7800abd1000e002af465c7800abd1000f7cc6f440006525382
noncomputable def c212trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e91be63cf8fa46f98f3e3e8abe63cf9a92af98f301e8abe63cf9a946f98f30000abe520cf4e662d7ea7d3998b5fa9f4e014d7ead4b80535fa8f4e014d7ead4b998b5fa800046f9483
noncomputable def c212tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2151348927678) c212trl c212trr
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2872627631817) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46f955f398dc0abdf3100157ca40010000), (unpackWindows 12 3 5 0x7d387a7352e539a9735c7d007a7352a71f2e3c0038000), c212t⟩
theorem c212tll_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tll.values = true := by
  decide +kernel
theorem c212tlr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tlr.values = true := by
  decide +kernel
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1051731524964) c212tll c212tlr (by decide +kernel) c212tll_closed c212tlr_closed
theorem c212trl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trl.values = true := by
  decide +kernel
theorem c212trr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212trr.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2151348927678) c212trl c212trr (by decide +kernel) c212trl_closed c212trr_closed
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2872627631817) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1150735247
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d950a5dd81b1481e0002925c1d95025dd81b196540977606c0075025dd809001d4297760240000000000801e454000002000075000002821481e0000925c
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x65965775b50f607910000143500765775b50f476595dd6d43d0001c0002505400075dd25415000000002140400005dd2450181e4800003426079200000d29
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 446763193819244) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d2451c0876545dd6cf8165951775b3e040000002147021d480029779d5952000a5de750001c000a5d4475200025de7565480009779d401d45dd6cf81
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1952009775b7b65965d6cf65480000297749031d48025dd6dec01d975b3d9525207800977519481e0003514a0001dd6cf6548765975b3d952
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 10870046) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 571269305112401) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0xa5dd09775775b00a5c0097000297749000080000), (unpackWindows 12 3 6 0x6548075205207996591d96401d96595076540075207910001c0000), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 446763193819244) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 10870046) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 571269305112401) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1150735267
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd0ff343ff10cfc40ff10c034cfcc000c4c0cc00000c00030f303031
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff3303cc03f330fcf03fe03ff800fe03fcb003ec03fb0ffe
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1150735327
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3333cccf0300ccc333003c00c0000030000c030c0
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83f33f340f20fc8c0d3c343f130c4f310034ccd
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1150735347
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc730cc3333ccc3033c00003000cc0300c
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0f20fc80fe3c34ccd3cc43f13034fcd
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 1150735387
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c4f31cf3330cc330031c0333c000333000003000c30030c
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf330fcc0330fc80fe30ccccd3f34f0d0fc4c0d03340f2
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 1150735447
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ce701b1fe4a39c06c7f91ce700b1fe4a39c02c7f90f4700b1fe401e8abefe91dfe00009b40000000040007a000050877f800026529fe000a9dc
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28ef800de45000e002af45cef8005e45a3be0017915cef800de45000e000a854003df69a15ff260000a04000000228100017da4a07fc980006a9
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1049852846052) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6d253820000055f678f47363977d01e8d8e5df4000004538201e858e5df5ce7363977d739c58e5df68e7163977d3d1c58e5df68e7363977d
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3d3e06c73ccf4f80b1cf373be06c73ce8ef81b1cf30000abed20dcef80b1cf3a7f80016339dfe000d8cea7f8003633a8ef80b1cf3
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2061047453902) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1052134178413) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x157d8157036202c4006800abed200140010000), (unpackWindows 11 3 5 0x7a7e8efb9dfa7f8eff007a1e8ea39ce7380038000), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1049852846052) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 2) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2061047453902) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 2) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1052134178413) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1150735527
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fccff303ccf00fc0ccf30c03303300000300003003c0
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0fcc0f23334fcd0fc8c0d0c34f3130c43310fc4f0d
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 1150735547
noncomputable def c220tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c4c3133c70fc0003000c0f33fc
noncomputable def c220tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ff80f23034ccd3f343f2
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  decide +kernel
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 1150735587
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc73fc00c4c3103f30fc0003000c0f03fc
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303f8cf30fcc0f233343cd3f343f2
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 1214735227
noncomputable def c222tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1e070a5db7990f81c2976de641e070000a4970f81c0002925c71e70a5db7991e3d400000a2880f50000028a1e71200000a28000000000080001d400000a0881c48000028a1c79c0002925c
noncomputable def c222tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x78f8176d971b203e05db65c6c79c7976d971b2071e5db65c6c0078176d971b001e000a5dc6c78f80029771b1e71e00a5dc6c1e071b65b7990f81c6d96de6481c78029771b203e000a5dc6c
noncomputable def c222tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 500949644140132) c222tlll c222tllr
noncomputable def c222tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3e03c000a50d5c78f2976e0450001db65b8095c78f000294351e03c000a50d40000000085010001c00025055e3e065b65c6c81c7996d971b001e065b65c6c80f8196d971b000072976e025
noncomputable def c222tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3e03c000a5d440000002147020001c000a5d45c78f000297511e03c000a5d45c79c00028d491e070000a3524780f6d96e0453e03ca5db8115c78f6d96e0453e03db65b8114f81c00028d49
noncomputable def c222tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132006515499077) c222tlrl c222tlrr
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 535592718195820) c222tll c222tlr
noncomputable def c222trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x81c7976d96cf801e05db65b3e78f8002976cfa03e000a5db3e79c7976d96cf9e71e00a5db3e81c7802976cf800005db65b1e0000196c91c08000000a5db1e0000196d96c7801e000a5db3e
noncomputable def c222trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x80f80028d3dc9e71e5db44f7281c78028d3dc801e000a34f7278f80028d3dc9e3e065b65b3e80f8196d96cfa071e65b65b3e80f8176d96cf9e71e65b65b3e0078196d96cf9e71e00a34f72
noncomputable def c222trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 532027761122110) c222trll c222trlr
noncomputable def c222trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x71e70a5db45ec781c2976d17b80f8196d13dc800002976c90300001b65b240e071e65b44f720078196d13dca03e05db44f720078176d13dc9e3e05db44f7279c7996d13dc9e3e065b44f72
noncomputable def c222trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x780f6d96d9833e03db65b660cf80f2976d9830001db65b660dc78f6d96d9830001ca5db660dc78f2976d98371e71b65b45ec781c6d96d17b3e071b65b45ec780f2976d983
noncomputable def c222trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272799838425467) c222trrl c222trrr
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 570776955932530) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1571964674) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x6d96ca5db65b6576d900a5c000a000080000), (unpackWindows 13 3 6 0x203e078f8001e081c79e71e3e070781c71e70f80f1e03dc78f0001c0000), c222t⟩
theorem c222tlll_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tlll.values = true := by
  decide +kernel
theorem c222tllr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tllr.values = true := by
  decide +kernel
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 500949644140132) c222tlll c222tllr (by decide +kernel) c222tlll_closed c222tllr_closed
theorem c222tlrl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tlrl.values = true := by
  decide +kernel
theorem c222tlrr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tlrr.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132006515499077) c222tlrl c222tlrr (by decide +kernel) c222tlrl_closed c222tlrr_closed
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 535592718195820) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trll_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trll.values = true := by
  decide +kernel
theorem c222trlr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trlr.values = true := by
  decide +kernel
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 532027761122110) c222trll c222trlr (by decide +kernel) c222trll_closed c222trlr_closed
theorem c222trrl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trrl.values = true := by
  decide +kernel
theorem c222trrr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trrr.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272799838425467) c222trrl c222trrr (by decide +kernel) c222trrl_closed c222trrr_closed
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 570776955932530) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1571964674) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 1214735247
noncomputable def c223tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc5b11aced5316c0151b5401f11aced530dc46b3b54c59c00014a007c0151b54000000004000770000508c35c00014a30dc0151b54
noncomputable def c223tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b86800a8b9000f59d7094003800a8b93e1a002a2e40038002715c3713aced5316c4eb3b5400000008a04003aa35c25
noncomputable def c223tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33368521556) c223tlll c223tllr
noncomputable def c223tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e1aa8d7134f8b000a7456e2c0029d16d8b000a7453e1a0029d15b86800a7453e2c002a2e5b8b000a8b9b62c002a2e6d86800a745
noncomputable def c223tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b8b5675c4d6e1b59d7136d86d675c4d3e2d59d7136d8b2a35c4db61aa8d7134f8b2a35c4d6e2ca8d7134f86d675c4d
noncomputable def c223tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1891574701133) c223tlrl c223tlrr
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3128481065145) c223tll c223tlr
noncomputable def c223trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f11acead807c0151ab6c3700546adb16c0151ab600000546a7800046b3a9e00000114e0800046a938200013aa4e080004eb3a9e
noncomputable def c223trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30dc46b36dac3700545b6b16c01516da01f11acdb6b16c4eb3ab6c5b11acead807c4eb3ab6c3713acead807c01516da
noncomputable def c223trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3357664819894) c223trll c223trlr
noncomputable def c223trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d86aa359e3000ea8d678cf86aa359e36e1aa8d678c0002a3548301f13acdb6b0dc4eb36dac5b13acdb680005675483
noncomputable def c223trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d8b56759e3b61b59d678cf8b56759e36e2d59d678cf86d6759e36e2ca8d678ed8b2a359e3000f59d678db86d6759e3
noncomputable def c223trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1068148939235) c223trrl c223trrr
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3396319524570) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3129779641421) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xaceaa8d6759c6b302a200280010000), (unpackWindows 11 3 5 0x18b630dc00f8b62cdc58f8b5b0d6e1a7c340038000), c223t⟩
theorem c223tlll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlll.values = true := by
  decide +kernel
theorem c223tllr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tllr.values = true := by
  decide +kernel
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33368521556) c223tlll c223tllr (by decide +kernel) c223tlll_closed c223tllr_closed
theorem c223tlrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrl.values = true := by
  decide +kernel
theorem c223tlrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlrr.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1891574701133) c223tlrl c223tlrr (by decide +kernel) c223tlrl_closed c223tlrr_closed
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3128481065145) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trll.values = true := by
  decide +kernel
theorem c223trlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trlr.values = true := by
  decide +kernel
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3357664819894) c223trll c223trlr (by decide +kernel) c223trll_closed c223trlr_closed
theorem c223trrl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrl.values = true := by
  decide +kernel
theorem c223trrr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trrr.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1068148939235) c223trrl c223trrr (by decide +kernel) c223trrl_closed c223trrr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3396319524570) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3129779641421) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 1214735267
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228101f805575939a38000281e69a0000a04f7e000ad4c000000004000780000508bdf80003532f7e0005d64
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x45382bdee02e78f4003800aac1bf340000e0807b8153e3d000eaae7894f7b8013e3dbdee004f8f4f7b80b9e3d
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534357) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b826fbf23f34002a75807b826fbf23dee09befcafcd00006aabf34000265afcd0005c9e0000055727afcd0005cb6
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7e00b97ebbdf8004dfac07e01537eb3df802e5fac0002ab948301ee5cbefc8f7b972fbf2bdee5cbefc8f7e00137eb
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 984022002) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91394946) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x2ab9017205540a98013001400140010000), (unpackWindows 9 3 5 0x5efc3df803f2fcd5ef73dee03dc0038000), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534357) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 984022002) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91394946) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 1214735327
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3333cccf0300ccc333003c00c0000030000c030c0
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0fccfcd03c83f23034f0d30c4f310034ccd
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 1214735347
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc730cc3333ccc3033c00003000cc0300c
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c83f203f8ccd3cc4c0d3c34fcd
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 1214735387
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3130c730cc3333ccc3033c00003000cc0300c
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0fe30ccf333f340f23034f0d33343f2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 1214735447
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cdcc03730310c03730cd000c4c3fc33ff0c03c00000c000303f03031
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff3cffcf33f300fcc33f303fccc0fe03ff80ff2cff3400f2003f8cffe
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 1214735527
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fccff303ccf00fc0ccf30c03303300000300003003c0
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f83f33f340f20fc830d3c34f3130c43313034ccd
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 1214735547
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c403130c70fc0003000c0f33fc
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0fe0ff80f23034ccd3f343f2
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 1214735587
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303403130c70fc0003000c0f33fc
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc0fe3f340f20fc83fe
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1278735207
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0f203f8c31000300000c4c0d
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 1029151287
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cc34330dccc34300d30cc7c331cc0340331c00c73031c003000000030300c0000c70331
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc0cef0338fcf20f3cb3cf2ff3c8ccf2033cb0cf2303c8c032003cb00f2f03cbccf2
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 1093151287
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3370323037c0d3334c3103c4031000000cc0c70f1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce00cfff2c0380ce0fcb3f2c3c8cf2f3c8ff2
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 389151387
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3000cc0ce0000c00f2000c8c03200338000d0c0c73031c003000000c000000c000c4300d
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 1029151387
noncomputable def c236t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0ce300cc030d300c800f2000c730310000030c0c0030300d
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c236t⟩
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  decide +kernel
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 389151587
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfc00ff300fcc3cf000fc033f3003cc30f00f000000033000fc03033c
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c73cf1cfcc430f1cc3c40c31cf0c4003103ff30ffccc0c73331
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197628) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc8cf32330c8033230cc80c0d0f0373ff1ccfc43ff10c034c032
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0ccfc33330c03c330f0c0fce33f3803ce30338ccce30f38c0c3
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197628) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 1029151587
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c7003c000c70031ccf00f3c00000300000cf03f3c0
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc34cf0df3c343f0dfc0340f0d0c037300d3c0370f0d
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f2cc3cb00f2303cbc0f2300cbc032ffc3430cdcc33400f2
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03ccc0cef0338c0f330fcbc3f2fc3c803f2c0fc8c00e
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 11918751207
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc003cc0030003cc0ce003c800ce0000c003200034300d0c0c400000c0000031cc0c4c032
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 12558751207
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033c003cc032003c8c0cecc0c4300d0000030c0000c4030d
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 20494751207
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc034330d0ccc733310c0340031cc0c40cc000000c0c0333000331
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0cfc0cce3333b003f033c8ccf2300c800f2303c8c0ce
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 21838751207
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f2f034ccdf3340f1c3c7031000003130c4c0d
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff00e033b0cecfc8ff233cbcf20fcbff2
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 22478751207
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf334032f03700d3034ccdc3c4c3103c40310000c00c0c400d
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3300fc0ceffcb00ec3383f2cfc8cf203cb0f2f3c8ff2
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 24718751207
noncomputable def c244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f10f3c73f31cf0c733310c3c40031cc0c40f000000033000fc000c31
noncomputable def c244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc80f32300c8cc3200cc8300d030343ff10cfc733f1cffc43c0d
noncomputable def c244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c244tll c244tlr
noncomputable def c244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f0c0fc33030cccc300f0cc3ce03f38ccce003c8c0ce00f38cfce
noncomputable def c244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc33fc03ffc0ffc00ffc03ff033fc00ff0c3fc3cfc0cff
noncomputable def c244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c244trl c244trr
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c244t⟩
theorem c244tll_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tll.values = true := by
  decide +kernel
theorem c244tlr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tlr.values = true := by
  decide +kernel
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c244tll c244tlr (by decide +kernel) c244tll_closed c244tlr_closed
theorem c244trl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trl.values = true := by
  decide +kernel
theorem c244trr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trr.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c244trl c244trr (by decide +kernel) c244trl_closed c244trr_closed
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 25358751207
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1c00023854000000008501000011752140562de34d35a8058b78934d6a00e2de34d35a801ce2c0000140562de00935a8058b7800096a00e2de00935a8000001a45d49600000000002000001c045d48e000076917523838b7800096a00e2de24d35a80
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x73800002c2800000021470200001d4851c08738b34d695791ce2c935a55e4058b24d695790162cd35a55e4738b009695791ce2cd69179d4058b35a45e751ce2c969179d4000045d4961d1ce2c001179d4058b00045e750162c969179d4058b00969579
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31236328981) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x59a45d2d28001601174b4a00739a45d2d2962de34d6a04658b78935a8118e2de34d6a04600738045d2d2962de0096a04658b7800008118e2de0096a04600058d69560b801ce25a5582e00058969560b801ce35a5582e38b7800008118e2de24d6a046
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2de80d34d35acb7a000934d6b2de80934d35ac001635a45d63000589691758c01ce35a45d632de80000935ac01ce00045d631ce60d35a455c059834d691571ce60935a455c7398000011171ce60025a455c05980096915701660935a455c01ce25a45d63
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201897822652675) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1984274978862) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x1a45d01174d35a24d68025a45d48d69125a44001134d34934d009340009000080000), (unpackWindows 8 3 6 0x58b78e2de0005801ce0162c738b0001c0000), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31236328981) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201897822652675) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1984274978862) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
