import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c170M : Machine 4 := unpackMachine4 15370597537
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03f3303c003f3f3f0ccfc0f3f00c0f3c3f0c0fc0c3f0cc0c00030c00c0303000fc033f0
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff1cffc4fff1f3fc70ff133fc43ff1f03c700f1303c73031f03f03031003c40ff1
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c008000230008ffcd0ff373fcdfff34cfcd03f370fcd0c33700cd30337c0cdcc337cfcd
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ffc0ffcc3ff300fc003fc00fc03ff3cf3833ceccf38c0ce0c03b300ef033bf3ce
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 15370597577
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce00fc00ec00bc0230380f10334c3c00c0c3030c4002
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 16650597357
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0023008c0e00c40f100c0c3000300cd
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 1) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 23050597217
noncomputable def c173t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f30380c2c308f0ec0080f1033433000c0c303cc3302
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c173t⟩
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  decide +kernel
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 24714597217
noncomputable def c174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3c3b0c230380c3c0080f1033433000c0c303cc3302
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c174t⟩
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  decide +kernel
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 24842597217
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3c3b0c230380c30c080cdc008f3000c0c3003c7302
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 25354597217
noncomputable def c176tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a2cf5be782a8a80109a0b62a0042682d8ac16f9a02a2b05be682a8ac16f9a02a2a0042682d8abd6f9a02a2af5be682a8abd6f9a0000a001a6800000000180000065bc6000003d6f180000af5be680002c16f9a0
noncomputable def c176tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x116c2df36554550b7cd9571542df36550000b7cd8540002de32810000034d8540542df3655b62c0042780a8b00109e0aa2c0042782a8b416f9e0b62cf5be780a8b416f9e0b62d05be7800000003281
noncomputable def c176tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2923594971616) c176tlll c176tllr
noncomputable def c176tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x316c0213ad9c550084eb6516c0213ad90150084eb6516c2df3ad9c5b0b7ceb651540213ad94550b7ceb6716c02136550150b7ceb6715402136550150084d955154021365545b0084d9571542df3ad9
noncomputable def c176tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d8b3d6fc2e2a2cf5bf0baa8b3d6fc2eaa2c65bf0bad8b0006c2e2a2c65bf0bad8b196fc2e2a2c001b0b916c000081ac5b00002068002bd6f40e000a0001038002996f40e000b05bd03aa8b0006c2e
noncomputable def c176tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579074) c176tlrl c176tlrr
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3396293572181) c176tll c176tlr
noncomputable def c176trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x150082ecf916c2debb3ec5b0b7aecf91542debb3ec5b0032ecf80542debb3ec550b7aecfb15400cbb3e0150032ecf915400cbb3eaa2c00430baa8b416fc2eb62d05bf0b8a8b0010c2eb62c00430b916c00cbb3e
noncomputable def c176trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2a8ac16f44eb62af5bd138a8ac16f44e2a2af5bd13aa8a996f44eb62a65bd13aa8abd6f44ec5b0000210b154000084245b0000210b16c020bb3ec550082ecf916c020bb3e45500002108a8a996f44e
noncomputable def c176trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1190781827902) c176trll c176trlr
noncomputable def c176trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x316c020b7b3c550082decd16c020b7b30150082decd16c2deb7b3c5b0b7adecd154020b7b34550b7adecc0002deb7b30150b7adeced8a801044e2a2a004113aa8a801044e0000032decf1542deb7b3
noncomputable def c176trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d8600105cf2a18004173ea8600105cfaa1905bd73c006416f5cf2a1905bd73ed86416f5cfaa18f5bd73c0063d6f5cf2a18f5bd73ea86196f5cf001865bd73ca86196f5cfb61865bd73ed863d6f5cf
noncomputable def c176trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1610638799) c176trrl c176trrr
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3129623376974) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724575910958) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1082def5bccb7820b5bd6032c0030000), (unpackWindows 13 3 5 0x62d845b16c5aa8b1516b62b5454a8ae2a8455002a00028000), c176t⟩
theorem c176tlll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlll.values = true := by
  decide +kernel
theorem c176tllr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tllr.values = true := by
  decide +kernel
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2923594971616) c176tlll c176tllr (by decide +kernel) c176tlll_closed c176tllr_closed
theorem c176tlrl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlrl.values = true := by
  decide +kernel
theorem c176tlrr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlrr.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579074) c176tlrl c176tlrr (by decide +kernel) c176tlrl_closed c176tlrr_closed
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3396293572181) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trll.values = true := by
  decide +kernel
theorem c176trlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trlr.values = true := by
  decide +kernel
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1190781827902) c176trll c176trlr (by decide +kernel) c176trll_closed c176trlr_closed
theorem c176trrl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trrl.values = true := by
  decide +kernel
theorem c176trrr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trrr.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1610638799) c176trrl c176trrr (by decide +kernel) c176trrl_closed c176trrr_closed
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3129623376974) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724575910958) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 25482597217
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0f300fcc0e0f0b3c23c3b30203370023cc003030c033003c70c2
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 10613217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c3b002cc0b0c23cc00f100c0c300cc00cd
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 74621297
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3c008cc2303833103c400c00c0c300c300cd
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 586621297
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cc0ec308cc23c3b00203c40cd0c3003030c0f300cc7302
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 714621297
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4331ccc4f310c3330c00c0c303030f0c
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3303b03303cccc203370cdc00bcc2
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 1226621297
noncomputable def c182t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f33308fc230380f1033430c00c0c300cc7002
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c182t⟩
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  decide +kernel
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 74621397
noncomputable def c183t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33038f0ec30b002cc08cc203c430c0cc433000c0c303cc00cd
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c183t⟩
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  decide +kernel
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 138621397
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c400c00c0c303cc030c
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0e3c3b0c2300b3023c08cc2
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 202621397
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc0e3c3b0c20c0b302330800203c40cd0c3003030c0f300cc7002
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 394621397
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38003330b302c308c0e033433103c4f3000c0c300c33002
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 458621397
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c400c00c0c303cc030c
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0e3c3b0c2300b3023c08cc2
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 522621397
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33038f0ec30b002cc08cc2033433103c4f3000c0c300c30002
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 586621397
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38003330b302c308c0e033433103c4f3000c0c300c33002
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 714621397
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38033330b302c308c0e033433103c4f3000c0c300c33002
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 842621397
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33433103c400c00c0c303cc030c
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc0e3c3b0c2300b3023c08cc2
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 1) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1034621397
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c0f0c0fc30003c0f030000c0c0300c0c0cc30
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000200c3400cd0c33430f1030c40331003c403f1
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c230c0bc3020cc0bcc02f000b0c023300b0302
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc30ce000cc3c0e0c038f00e33038fc0e
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1098621397
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38033330b302c308c0e033433103c4f3000c0c300c33002
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1162621397
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc0e3c3b0c2cc080c233080cd0cc40f13cc003030c03300c33002
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1226621397
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203c40cdc00830c00c0c303cc0331
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303ccc0e330b3c23f08f0e
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 74621497
noncomputable def c196tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303cc3c3000c303030c0330
noncomputable def c196tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf333c3cf3c3c00f303c30f033c
noncomputable def c196tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c196tlll c196tllr
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303400dc034ff133c7cf1ffc40f13cc7f310cc703130c7c31ccc70f1
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c196tll c196tlr
noncomputable def c196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0b3023c0bc02c008c020c0bccdc334ccdfc3430dcc34f0d0334002
noncomputable def c196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fc03f338c033c0cf0ef03b30ec03b0c2330bcc2303bf0e
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tlll_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tlll.values = true := by
  decide +kernel
theorem c196tllr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tllr.values = true := by
  decide +kernel
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c196tlll c196tllr (by decide +kernel) c196tlll_closed c196tllr_closed
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trl.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trr.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 714621497
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfbe9939e8000a001b2a00fb80064e403ee3d327a0000335479400000000602e9b800018000006cd1e500004f54794
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a6698f400000d981503ee01e98940004f4c28103ef39ce7a000000032810000cd30a040001b30281
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67564419560) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438007ce73d5d01540000c08007e993d5d000139e98f5f748003d5d001e3d33574007b273d5d
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f39eaf4c007e99abd3001ec9eaf4df748000b9b000ac9ea8c8002ce7aa32000a036690800780d9bd3
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781822514) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52930109) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf4c9eb4cd007a01b339cd939e9931e9800180018000), (unpackWindows 5 3 5 0x1f7001efba40028000), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67564419560) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781822514) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52930109) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 74621597
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33038f0ec30b002cc08cc203c433c0cc4f3000c0c3000f00cd
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 138621597
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400d00f033c00c0c303cc0031
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33308c0e3c38f02c008c02cc0b0c2
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 1) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 1) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 202621597
noncomputable def c200tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0080f103340023cc033c00c0c300cc0331
noncomputable def c200tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303830e3c38cc2cc080c2c30800e
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c200t⟩
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tl.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 1) c200tr.values = true := by
  decide +kernel
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 394621597
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33038f0ec30b002cc08cc203c433c0cc433000c0c303cc00cd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 458621597
noncomputable def c202t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380c3330b302c308c0e033433103c4f3000c0c300cf3002
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c202t⟩
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  decide +kernel
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 522621597
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33038f0ec308302cc08cc2033433103c4f3000c0c300cf3002
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 586621597
noncomputable def c204t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c0030c0cc0ec308cc23c3b00203c40cd0cf003030c0f300cc7302
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c204t⟩
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  decide +kernel
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 778621597
noncomputable def c205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303433103c400d00f033c00c0c303cc0031
noncomputable def c205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc23038f0ecc08f020337002300b0c2
noncomputable def c205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c205tl c205tr
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c205t⟩
theorem c205tl_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tl.values = true := by
  decide +kernel
theorem c205tr_closed : every (GhostNGram.checkLocal c205M c205S 1) c205tr.values = true := by
  decide +kernel
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c205tl c205tr (by decide +kernel) c205tl_closed c205tr_closed
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 842621597
noncomputable def c206t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380f3330b302c308c0e033433103c4f3000c0c300cf3002
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c206t⟩
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  decide +kernel
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1098621597
noncomputable def c207tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf00c3130cc0f330030f0cc300f0c03030000c0c0303c0c0fc30
noncomputable def c207tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc002f000830cd0f337000200fc4030d003c430f10f3c400cd
noncomputable def c207tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c207tll c207tlr
noncomputable def c207trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33083cc2f030830c2c330bc3020cc0b03023300bcc0230c0b00c2
noncomputable def c207trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3033ccf30e0c3383cce0f038fc0e0c038f00e33038c30e
noncomputable def c207tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c207trl c207trr
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c207t⟩
theorem c207tll_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tll.values = true := by
  decide +kernel
theorem c207tlr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tlr.values = true := by
  decide +kernel
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c207tll c207tlr (by decide +kernel) c207tll_closed c207tlr_closed
theorem c207trl_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trl.values = true := by
  decide +kernel
theorem c207trr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207trr.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 2) c207tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c207trl c207trr (by decide +kernel) c207trl_closed c207trr_closed
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 2) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1162621597
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30020cc40f10334f3000c0c300cc033c
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc0e3c3b3c2c308cc20f08fc2
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1226621597
noncomputable def c209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f1033433c00c0c303cc0331
noncomputable def c209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccf0e03ccfc2c308cc2cf08c0e
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  decide +kernel
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 10629217
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c38302cc0b0c203c40cd00c0c303cc3002
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 2634637217
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff103373f1f3c43f13fc70f1c3c00f1f0c0030c0c0c3003c0cf1
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3ff03cc0cf030c3fccef038ccec03bccd000b0023038303
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 1) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 7754637217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3000830cdc000803f1003c430f100334fc30330c03c303c0c00030300c03030030c000f0
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c33803030f038f00e33038fc0e30038c302f0c0bcc02c3008cc02c0c08300e
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 10314637217
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf000b00023000800cd0c3c403f10c33400f00f0c0fc303c0c00030300c03030330c000f1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0c33803030f038f00e33038fc0e30038c302f0c0bcc02c3008cc02c0c08300e
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 2) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 2) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 15434637217
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff103373f1f3c43f13fc70f1c3c00f1f0c0030c0c0c3003c0cf1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfff03cc0cf030cffccef038ccec03bccd000b0023038303
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 20554637217
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccd0033430cd0f3c400f10c3c403f1003c0c3303ccc03030000c0c0303c0c00cf0
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f33803033cc38f00e30c3830ce3003b0cc2f330b00c23000bc002f0308300e
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 23114637217
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030cc033303ccc0f030000c0c0300c0c00330
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccd0033430cd033343cf1003c430f1033c403f1
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc20330b0cc233308c0c23000bc002c030bc0c2
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0c3383cce00c0c330e0c038f00e30c38f30e
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 138637217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303c008c0e03c403030c00cd
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 202637217
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0c0f0c2cc080c230380f1033433000c0c303cc3002
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 1546637217
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038303030c0cd00c0c3003c7002
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 7946637217
noncomputable def c220t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038303030c0cd00c0c3003c7002
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c220t⟩
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  decide +kernel
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 10506637217
noncomputable def c221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e0c0c0c3033400200c0c3003c7002
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c221t⟩
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  decide +kernel
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 14346637217
noncomputable def c222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038303030c0cd00c0c3003c7002
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c222t⟩
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  decide +kernel
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 20746637217
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c0f330003c0f030000c0c0300c0c0c330
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300083ccdc000800cd0c3c43cf100fc430cd
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c223tll c223tlr
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfc0cc3000fc03030c3383cce0030cc30e0c038f00ef330b00c2f030b0cc230038f30e
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 23306637217
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fcf0ec308c0e0c0f30203370023cc003030c033003c40c2
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 394637217
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0c0f302c308c0e03c40cd00c0c303cc3002
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 458637237
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c38f02300b302c3080cd00c40f13cc003030c03300033002
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 458637257
noncomputable def c227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c400c00c0c303cc030c
noncomputable def c227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c3b0c2300b3023c08cc2
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  decide +kernel
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 458637277
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80f1033400c00c0c303cc0031
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c38f023008302cc0b0c2
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 458637297
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0e000f0c2cc08f02303b00203c40cd003003030c0f3000c4c02
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 458637337
noncomputable def c230t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c300033002
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c230t⟩
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  decide +kernel
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 458637357
noncomputable def c231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c300033002
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c231t⟩
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  decide +kernel
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 458637377
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c38f02300b302c30800203c40cd003003030c0f3000c7002
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 458637397
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf0e000f0c2cc08f02303b00203c40cd003003030c0f3000c4c02
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 458637437
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c3000f3002
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 458637477
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c3000f3002
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 458637497
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203c400d033403c00c0c303cc0031
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03000cc030c0cc0ecc08f02c308f0e
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 458637557
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033038f0e3c08c02cc0b0c2033403103c4f3000c0c3000f3002
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 458637577
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c4f3000c0c300cc003c
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c380c2300b3023c0b0c2
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 458637597
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd00c433103c403c00c0c303cc033c
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33038f0e0c0f0c2300b3023c08cc2
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 522637217
noncomputable def c240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38303cc0b0c230380cd0008f3000c0c3003c7002
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  decide +kernel
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 586637217
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc303c308c0e3c380cdc008f3000c0c3003c7302
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 714637217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3cdc008c0e3fc00f100c0c3033c00cd
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 2058637217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc337ff103373f1f3c43f13fc70f1c3c00f1f0c0030c0c0c3003c0cf1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3ff33ccccf330c3fccef038ccec03bccd000b0023038333
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 3338637217
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf337cf103370cd03c70f100c0c30f0c0cf1
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fccccf33303bc0e0ccff33
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 4618637217
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f133c40cd0cc0f3000c0c30f0c3f30
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff0e0ccc30f303bc0ecc080c2c308f0e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 8458637217
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd3000800f10c3c400cd030c03c30000c030303c0c0fc30
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c3c0e3f0380333f0c08300e3300bcc0230c08f00e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 11018637217
noncomputable def c247tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xb0020334ccdf337f3003c7c3000c0c303cc0cf1
noncomputable def c247tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3ff0e0ccc30f303bc0ecc0b0c20038f0e
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c247t⟩
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tl.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 1) c247tr.values = true := by
  decide +kernel
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 14858637217
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4ff0ffc00f1f0c0cf000c303030c3cf0
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f37ccd0f373cd03370cdf3c4ff1ffc4ccd
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf380cec33bccec038c0e000b002003bc0e
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcf33ff38333cccff33
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 16138637217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffc0ec008c0e0cccccdf3c40cd03c403030c3c3033c7ccd
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 21258637217
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300020c3343ccd00fc430f10f3c400cd033c0c3303ccc03030000c0c0303c0c000f1
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc033f0c338c30e3cc383cce0c03bccc23003bc0c2f000b00c2c3308f00e
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 22538637217
noncomputable def c251tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334cf10334ccd3cc3f3000c0c30f0c00f1
noncomputable def c251tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3330cfcf3ff038f0ecc0b0c2303bf0e
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  decide +kernel
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 23818637217
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cd033343cf10c3c40cf10033433303ccc0f030000c0303000cc000f1
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33300cfc330e0c038f00e3cc380cc233308c0c23000bc002f030bccc2
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 25098637217
noncomputable def c253tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1ccc0f30fcc3c3000c303030c0330
noncomputable def c253tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc37c0d3c37ff133c7cf13fc4c0d
noncomputable def c253tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c253tlll c253tllr
noncomputable def c253tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302000b0020c08fcdc334ccdf337fcd
noncomputable def c253tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef03800ec3083c2cf0b00e
noncomputable def c253tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c253tlrl c253tlrr
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c253tll c253tlr
noncomputable def c253trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f3b3ceff3b0ce3c3bf0e033bcce
noncomputable def c253trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfcf30fcf0f33ccff3303cccf3
noncomputable def c253trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c253trll c253trlr
noncomputable def c253trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc33fccfcc3fffcc03fc0ffc3f
noncomputable def c253trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcff03ff0ff33fc3ff
noncomputable def c253trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16191) c253trrl c253trrr
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c253t⟩
theorem c253tlll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlll.values = true := by
  decide +kernel
theorem c253tllr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tllr.values = true := by
  decide +kernel
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c253tlll c253tllr (by decide +kernel) c253tlll_closed c253tllr_closed
theorem c253tlrl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlrl.values = true := by
  decide +kernel
theorem c253tlrr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlrr.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c253tlrl c253tlrr (by decide +kernel) c253tlrl_closed c253tlrr_closed
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trll_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trll.values = true := by
  decide +kernel
theorem c253trlr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trlr.values = true := by
  decide +kernel
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c253trll c253trlr (by decide +kernel) c253trll_closed c253trlr_closed
theorem c253trrl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trrl.values = true := by
  decide +kernel
theorem c253trrr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trrr.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16191) c253trrl c253trrr (by decide +kernel) c253trrl_closed c253trrr_closed
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 842637257
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c008cc230380f100c0c300c300cd
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 842637277
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333038f0ec30b3020308cc2033430c03c433000c0c303cc3002
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 842637297
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc2303833303c40cd00c0c300c33002
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 842637337
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0ccccc2cc0b0c230380f10334f3000c0c300c33002
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 842637357
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33403103c400c00c0c303cc030c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc0e3c3b0c2300b3023c08cc2
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 842637377
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c38333330b302c308c0e00080f10334f3000c0c300c33002
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 842637397
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0080f1033400c00c0c303cc030c
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccf0e00cccc2cc08f02c308c0e
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 842637437
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e0ccccc20f370023f0833c03c4cf000c0c303fc00cd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 842637477
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333c008cc230380f100c0c300cf00cd
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 842637557
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e0ccccc2cc0b0c230380f10334f3000c0c300cf3002
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 842637577
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333038f0ec30b3020308cc2033433c03c433000c0c303cc3002
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 842637597
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0f3303b0c23308f0ec0080f10334f3000c0c300cf3302
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 2186637217
noncomputable def c266tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c3c00f1c3c7c3000c303030c00f0
noncomputable def c266tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd3337ff10fc73f13fc40cd
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c266tll c266tlr
noncomputable def c266trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfcce0ccfc0ec00b00e3038cce
noncomputable def c266trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0ffccccf3f3cc30f
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c266t⟩
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tll.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tlr.values = true := by
  decide +kernel
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trl.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266trr.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 11146637217
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303833333cc0cd00c0c3003c7002
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 23946637217
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c433303ccc000f13c0c00330000c0c0300c0c0c330
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c2c0008c002f00080ccd0f3c400cd0c3343ccd
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30e30038300e3c038ccc2f03080cc2c330bccc2
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33f0f3ccf03f00cfc03333cc3830ce0f33830f3
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 2314637217
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccd0033430cd0f3c400f10c3c403f1003c0c3303ccc03030000c0c0303c0c00cf0
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f0f33803333cc38f00e30c3830ce3003b0cc2f330b00c23000bc002f0308300e
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 2) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 3594637217
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ccc0f330033c0f030000c0c0300c0c0c330
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00080ccd0f33400cd033c43cf100fc430cd
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038ccc2f330bc0c2f000b00c23030b0cc2
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3cce00cccf30e3c038c30e0cc3830ce
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 4874637217
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf030cc033303ccc0f030000c0c0300c0c00330
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020c3340ccd0f33403f10c3c40cf10f3c400cd
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c271tll c271tlr
noncomputable def c271trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc20330b0cc233308c0c2f000800c2c030bc0c2
noncomputable def c271trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0c3383cce00ccc330e0c038f00e30c38f30e
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trl.values = true := by
  decide +kernel
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trr.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 8714637217
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc03c303f0c0c3303c0c00c30000c0c0300c0c0cc30
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00083ccdc0008c00200fc400cd003c430f10f3c430cd
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3312) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003bc0c2c330bccc230c0bc3023300bcc02c0c0b00c2
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c30ce0f33803333f038c30e3c038cc0e0f038f30e
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3312) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 2) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 11274637217
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c0fc3030cc0f3303c0c0cc30000c0c0300c0c03c30
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300b00023000bc0020033430cd0c3c43cf100fc43ccd
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3003bc0c2c330bccc230c0bc3023300bcc02c0c0b00c2
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c30ce0f33803333f038c30e3c038cc0e0f038f30e
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 12554637217
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0033c0fc3030cc0f3303c0c0cc30000c0c0300c0c03c30
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc300b00023000bc0020033430cd0c3c43cf100fc43ccd
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b0cc2f3308c00ef0c0b00c2f300b030230c0bc0c2
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c3cce030cc033330c38f30e330383c0e3f03830ce
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 15114637217
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c0cf303fcc030f03c0c0c330000c0c0300c0c0f330
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020c3343ccd00f3403f1003c430f10f3c400cd
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ec0f0bc3c23003b0cc2f000b00c2f030bccc2
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f338033303cccff0e30c38f30e33c3830ce
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0x3c3300), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 2) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 2) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 16394637217
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300020c3343ccd00fc430f10f3c400cd033c0c3303ccc03030000c0c0303c0c000f1
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc033f0c338c30e3cc383cce0c03bccc23003bc0c2f000b00c2c3308f00e
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 2) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 2) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 21514637217
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300020c3343ccd00fc430f10f3c400cd033c0c3303ccc03030000c0c0303c0c000f1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc033f0c338c30e3cc383cce0c03bccc23003bc0c2f000b00c2c3308f00e
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 22794637217
noncomputable def c278tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ccc0f330033c0f030000c0c0300c0c0c330
noncomputable def c278tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00080ccd0f33400cd033c43cf100fc430cd
noncomputable def c278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c278tll c278tlr
noncomputable def c278trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30038ccc2f330bc0c2f000b00c23030b0cc2
noncomputable def c278trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3cce00cccf30e3c038c30e0cc3830ce
noncomputable def c278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c278trl c278trr
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c278t⟩
theorem c278tll_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tll.values = true := by
  decide +kernel
theorem c278tlr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tlr.values = true := by
  decide +kernel
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c278tll c278tlr (by decide +kernel) c278tll_closed c278tlr_closed
theorem c278trl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trl.values = true := by
  decide +kernel
theorem c278trr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278trr.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c278trl c278trr (by decide +kernel) c278trl_closed c278trr_closed
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 24074637217
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf030cc033303ccc0f030000c0c0300c0c00330
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020c3340ccd0f33403f10c3c40cf10f3c400cd
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c279tll c279tlr
noncomputable def c279trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00ec3308ccc2f330bc0c2f000b00c2303080cc2
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc3cce00cccf30e3c038c30e0cc3830ce
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  decide +kernel
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
