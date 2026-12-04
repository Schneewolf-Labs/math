import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c1548M : Machine 4 := unpackMachine4 1752667217
noncomputable def c1548tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x108624a83d8421892a0f610b8003c210001892a0f4008624a83d000001aa074000624a81d0000000060217400001800000000c80410b8003c21
noncomputable def c1548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x624c3820020000eea81080f1485d84203c521740000064382042001aa176108006a85d00203c499041080f1264184203c499040080f1485d
noncomputable def c1548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15803969) c1548tll c1548tlr
noncomputable def c1548trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8007895e042001e257a108624c7c2042001e2f4a1080078bd200018931f08008624c7c200203c4aea81080f12baa84203c4aea8108624c7c2
noncomputable def c1548trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x842e000d58e1078f12533042e01e292e10b8078a4b000e3c494cc0078f12533042e000103e10b800040f000e000d44c1078f12533
noncomputable def c1548tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269890709854) c1548trl c1548trr
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269890231210) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c480018000), (unpackWindows 6 3 5 0x210b8217842008400080000), c1548t⟩
theorem c1548tll_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tll.values = true := by
  decide +kernel
theorem c1548tlr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tlr.values = true := by
  decide +kernel
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15803969) c1548tll c1548tlr (by decide +kernel) c1548tll_closed c1548tlr_closed
theorem c1548trl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548trl.values = true := by
  decide +kernel
theorem c1548trr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548trr.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269890709854) c1548trl c1548trr (by decide +kernel) c1548trl_closed c1548trr_closed
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269890231210) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 1755867217
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c30c03c030e00cc800f20cc0c0c0d00c3400c1000c0c0300c3040c32
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 2) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 1759067217
noncomputable def c1550tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1ca41924009729064904a5482a4f4000520a93d0025482a4f6529520a93d04b2000f884000006a91d0001482a47400000032010000000060259400001800001ca4080652c8003e21
noncomputable def c1550tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x90003caa94a4000f2a8000520438294a5ca6a594000006438200014830e0a5290f969650025ca6a596529006a96594a5ca41924129006a96504a43e5a594129729a965
noncomputable def c1550tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79845459529) c1550tll c1550tlr
noncomputable def c1550trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4b2000103e52c800040f04a43e533a8129007ca6694a401f299a5290f94cea94a401f3368129520c7ca94a54831f28000520c7ca04a5ca432aa5297290caa00254831f28009007ca66
noncomputable def c1550trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x252c807cb5394b2000d5cc1290f9484b00003e5212c0090f9484b94a43e5212e527f29053304b23e5350c007f290533000fca4144c003f290533049fca414ce52c8f94d43
noncomputable def c1550tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537683) c1550trl c1550trr
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2536049834) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7c1f29ca400018000), (unpackWindows 6 3 5 0x252c825994a409480090000), c1550t⟩
theorem c1550tll_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tll.values = true := by
  decide +kernel
theorem c1550tlr_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tlr.values = true := by
  decide +kernel
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79845459529) c1550tll c1550tlr (by decide +kernel) c1550tll_closed c1550tlr_closed
theorem c1550trl_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550trl.values = true := by
  decide +kernel
theorem c1550trr_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550trr.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537683) c1550trl c1550trr (by decide +kernel) c1550trl_closed c1550trr_closed
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2536049834) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 1768667217
noncomputable def c1551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20cf8cc3330430d00c30300304332
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1551t⟩
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  decide +kernel
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 1771867217
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccc3303cf3ef3c833efcf80f20c343323304030c0c00c1f304cf2
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 1775067217
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20cf8cc3330430d00c30300304332
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 1784667217
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c10ff0400c10c3040cc1333c0c3f0000c0c030303c0cff0
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c3cc30c03c330f00cf80f3e00cc800f2033c830c3
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 1787867217
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc10030430c10cf04c3f0000c0c030303c0cff0
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0c30c300f0cc3c033e00cc800f2033c80f3e
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 1791067217
noncomputable def c1556tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x560c91d04b2000f88400000032010001cac0804000006c91d966c01ad7c259b0d6b5f0000000006025940000180966c000d7c259b2d6b5f0
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x560438200015838e0a52cad6be590025caea594000006438204b235af96652c8d6be590001cac1d2412c806be5994b201af96412cad6be59
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2554566032929) c1556tll c1556tlr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12c800040f000e000d84c1292d7cae604a43e573a81292f95cea002435f2b981290d7cae60025cac32c8009007cae604a401f2b980092d7cae6
noncomputable def c1556trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x94b2b5f2d5c0092f9584b94b201f2d5e52c8d7cb5700003e5612c0090f9584b000fcac18ec12c8f95d4304b2be5750c0002f9584b
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1059784211) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2415934642) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb5f06be007c5f2a3e579582d6b1ad601ac0018000), (unpackWindows 5 3 5 0x4a5904b209480090000), c1556t⟩
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tll.values = true := by
  decide +kernel
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlr.values = true := by
  decide +kernel
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2554566032929) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trl.values = true := by
  decide +kernel
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trr.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1059784211) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2415934642) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 3010267217
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d00c8c0d0c3730dc30400d00c3001030700d
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3303cc03f00ccc33cc80f230c8332cccb0f2
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 4290267217
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320c3730d3c3400d00c00c1c30700d
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f300ccc3f30c0f20ccb3323ccb0f2
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 5589467217
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00ec00ccc30c3433200c0c0103040f2
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 5605467217
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cc0f03c803ec00c30d0334c0100c0c300304332
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 5621467217
noncomputable def c1561tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0073f00004cf000c00f0c3c03f0
noncomputable def c1561tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c10c073013c070c1
noncomputable def c1561tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1561tlll c1561tllr
noncomputable def c1561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc80f2c3cb33230c83323cc80320f373cdcc3700d303430d3c37032
noncomputable def c1561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1561tll c1561tlr
noncomputable def c1561trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c3fe000f33e00fb03e0cf80fe
noncomputable def c1561trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30cf03f00c303cc0ff03
noncomputable def c1561trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1561trll c1561trlr
noncomputable def c1561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf3c3c0cf333c30fc03cc0fff0c3c3cf0cfc3003f30f
noncomputable def c1561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1561trl c1561trr
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1561t⟩
theorem c1561tlll_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tlll.values = true := by
  decide +kernel
theorem c1561tllr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tllr.values = true := by
  decide +kernel
theorem c1561tll_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1561tlll c1561tllr (by decide +kernel) c1561tlll_closed c1561tllr_closed
theorem c1561tlr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tlr.values = true := by
  decide +kernel
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1561tll c1561tlr (by decide +kernel) c1561tll_closed c1561tlr_closed
theorem c1561trll_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561trll.values = true := by
  decide +kernel
theorem c1561trlr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561trlr.values = true := by
  decide +kernel
theorem c1561trl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1561trll c1561trlr (by decide +kernel) c1561trll_closed c1561trlr_closed
theorem c1561trr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561trr.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1561trl c1561trr (by decide +kernel) c1561trl_closed c1561trr_closed
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 10725467217
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f200f8cc30c340cd00c0c300304332
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 14533467217
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333730d3c370c100c3c30030430d
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccc3f30f0f2ccc8f3203cb00e
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 14536667217
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d333700d0c3730d03070c100c3c30000400d
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc330ff00e300ccc33cc80f2c0c8332cccb0f2
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 14539867217
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430dcc34f0dc30400d00c3c30030700d
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc03330fcc303cb0f20ccb3323ccb00e
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 14543067217
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3334032cc34c0d0c34f0d00340c1c30400100c3c30c00700d
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc330ffc03000cc03330c0f2c3cb33230c83323ccb00e
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 14549467217
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc330fc00e0cc80f2c03830d0337c3000c0c300304ccd
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 14552667217
noncomputable def c1568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fcc03330c00e0cc80f2c038ccd003430d3004030f0c00010304032
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1568t⟩
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  decide +kernel
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 14555867217
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33340320c3730d3c3400dc0340c100c3c30c304c0d
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3f300fc03330c0f2c3cb33230c83323ccb00e
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 14559067217
noncomputable def c1570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc330ff00e0cc80f2300c30d33340c100c3c300034032
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1570t⟩
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  decide +kernel
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 14565467217
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33730d3c340cd03070c100c0c30f0c030d
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff03e330fcc303cb0f20ccb3323cc803e
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 14568667217
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0c3730d3c340c100c3c3030070c1
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc0f8cc3f30f0f2ccc8f3203c803e
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 14571867217
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33340320c3730d3c3400dc0340c100c3c30c304c0d
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3f300fc03330c0f2c3cb33230c83323ccb03e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 14575067217
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430dcc34f0dc30400d00c3c30030700d
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc03330fcc303cb0f20ccb3323ccb03e
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 14584667217
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcd0c33433cd0ff040cc10cf04030d00304f3f03ffc0f0f0000c0f0303f3c030c1
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc3f3f0f30ccffe0c30c303f333f80f3e303f8c03e003c80cf200cf8c3fe
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 2) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 14587867217
noncomputable def c1576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3fc0f8cf2f3c8cc30cc8ccdf3340c100c3c300c340f2
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1576t⟩
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  decide +kernel
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 14591067217
noncomputable def c1577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f2c0f8cc30c34ccd00c3c300304332
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1577t⟩
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  decide +kernel
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 15813467217
noncomputable def c1578tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3430c100f0703c13c00400c1000c0c030003c300c1
noncomputable def c1578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00cb0f0df3c340032c0c37c30df0034f00d00c340f0d
noncomputable def c1578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1578tll c1578tlr
noncomputable def c1578trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fc800f2c03c803f203ccb0f3200ccb0332f0ccbcf32
noncomputable def c1578trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc33c3ccf0c303fcc00c30c300c3b030e0c00f30c3
noncomputable def c1578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1578trl c1578trr
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c1578t⟩
theorem c1578tll_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tll.values = true := by
  decide +kernel
theorem c1578tlr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tlr.values = true := by
  decide +kernel
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1578tll c1578tlr (by decide +kernel) c1578tll_closed c1578tlr_closed
theorem c1578trl_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trl.values = true := by
  decide +kernel
theorem c1578trr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578trr.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1578trl c1578trr (by decide +kernel) c1578trl_closed c1578trr_closed
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 2) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 15845467217
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc33430dcc34f0df0040c100c0c30f0c30c1
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc330ff03e30f8cc303cb0f20ccb3323cc803e
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 17090267217
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc340320c3730d3c3700d30370c100c00c10037c0d
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3f300fc03330ff3203cb332f0c83323ccb0f2
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 20930267257
noncomputable def c1581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc330fc33203c8c03003430d00c00cc0304032
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1581t⟩
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  decide +kernel
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 20930267457
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d3c3700d303430d03070c100c00fcc3f000d
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc03330fcc33cc80f2c0c8332cccb0f2
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 22213467217
noncomputable def c1583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c800e330c0cd00c00c10c34332
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1583t⟩
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  decide +kernel
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 22245467217
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200f8cc30c340cd00c0c300304332
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 450331237
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d3cf40c1c30433dc030ccc00c0cf0f3c3ccc
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf32fcc8cc3fff43320ff73fd3ff7332
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 453531277
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf70c10cf733d3333ccc00c0cf0f3c00c1
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff32c038cc30ccb332cff4ffdfff4f32
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 456731277
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf733d3cf703dc30403d0cf40013333cccf3c003030c0cf030300c1
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3300ccc3fccb3323ccb00ec0cbffd00cb3fdc3f43fd3ff4332
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 459931277
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3dccf4f3dc0f70c100f433df330c0c3330cf000c0c30f3c00c1
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3300ccc3fccb3323ccb00ec0cbffd00cb3fdc3f43fd3ff4332
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 463131277
noncomputable def c1589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x7c0c3333ccc33c3cf000c0c30f0c0c0c
noncomputable def c1589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf433dccf4f3dc0f4c3d03070c100f7c3d
noncomputable def c1589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12289) c1589tll c1589tlr
noncomputable def c1589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c1589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cc03f00ccc3fccb00e0ccb3323cc8003
noncomputable def c1589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1589trl c1589trr
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1589t⟩
theorem c1589tll_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tll.values = true := by
  decide +kernel
theorem c1589tlr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tlr.values = true := by
  decide +kernel
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12289) c1589tll c1589tlr (by decide +kernel) c1589tll_closed c1589tlr_closed
theorem c1589trl_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trl.values = true := by
  decide +kernel
theorem c1589trr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589trr.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1589trl c1589trr (by decide +kernel) c1589trl_closed c1589trr_closed
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 469531277
noncomputable def c1590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3330c0cf030cf000c0c30f0c3cf0
noncomputable def c1590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf733d3cf703d03070c100f433d
noncomputable def c1590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c1590tll c1590tlr
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc03330ff32ccc8f32c03b0323ff7ffd0ff70fd33f7cfdcff4332
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1590t⟩
theorem c1590tll_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tll.values = true := by
  decide +kernel
theorem c1590tlr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tlr.values = true := by
  decide +kernel
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c1590tll c1590tlr (by decide +kernel) c1590tll_closed c1590tlr_closed
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 1) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 472731277
noncomputable def c1591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c007c0c3333ccc33c3cf000c0c30f0c0c0c
noncomputable def c1591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf7c3d0cf733d00f703df0040c1c304c3d
noncomputable def c1591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c1591tll c1591tlr
noncomputable def c1591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbffd00cb0320ff73fdc3f4cfdf3f4ffd
noncomputable def c1591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc0e300fc03003b00eccc8f32fcc8c0e
noncomputable def c1591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1591trl c1591trr
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1591t⟩
theorem c1591tll_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tll.values = true := by
  decide +kernel
theorem c1591tlr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tlr.values = true := by
  decide +kernel
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c1591tll c1591tlr (by decide +kernel) c1591tll_closed c1591tlr_closed
theorem c1591trl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591trl.values = true := by
  decide +kernel
theorem c1591trr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591trr.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1591trl c1591trr (by decide +kernel) c1591trl_closed c1591trr_closed
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 475931277
noncomputable def c1592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3033c0c3330cf000c0c30f0c3cf0
noncomputable def c1592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf4c3dc30403dc0f7c3d
noncomputable def c1592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1592tll c1592tlr
noncomputable def c1592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c1592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330ff320ccb3323ccb00e
noncomputable def c1592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1592trl c1592trr
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1592t⟩
theorem c1592tll_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tll.values = true := by
  decide +kernel
theorem c1592tlr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tlr.values = true := by
  decide +kernel
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1592tll c1592tlr (by decide +kernel) c1592tll_closed c1592tlr_closed
theorem c1592trl_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trl.values = true := by
  decide +kernel
theorem c1592trr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592trr.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1592trl c1592trr (by decide +kernel) c1592trl_closed c1592trr_closed
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 479131277
noncomputable def c1593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3033c0c3330cf000c0c30f0c3cf0
noncomputable def c1593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433dccf4c3dc30403dc0f7c3d
noncomputable def c1593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1593tll c1593tlr
noncomputable def c1593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c1593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330f00eccc8f32fcc8c03
noncomputable def c1593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1593trl c1593trr
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1593t⟩
theorem c1593tll_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tll.values = true := by
  decide +kernel
theorem c1593tlr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tlr.values = true := by
  decide +kernel
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1593tll c1593tlr (by decide +kernel) c1593tll_closed c1593tlr_closed
theorem c1593trl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593trl.values = true := by
  decide +kernel
theorem c1593trr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593trr.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1593trl c1593trr (by decide +kernel) c1593trl_closed c1593trr_closed
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 485531277
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3dccf4f3dc0f70c100f433df330c0c3330cf000c0c30f3c00c1
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c0f8f32fcc8c030ccbffdc0cb3fdc3f43fd3ff7332
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 488731277
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3dc30433dccf7ccc3007cf000c0cf033300c1
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30ff3200fb03e0ccb332cff4ffdfff4f32
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 491931277
noncomputable def c1596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3033c0c3330cf000c0c30f0c3cf0
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf4c3dc30403dc0f7c3d
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1596tll c1596tlr
noncomputable def c1596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c1596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330f03eccc8f32fcc8c03
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1596t⟩
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tll.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlr.values = true := by
  decide +kernel
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trl.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trr.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 495131277
noncomputable def c1597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3dccf4f3dc0f70c100f433df330c0c3330cf000c0c30f3c00c1
noncomputable def c1597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c0f8f32fcc8c030ccbffdc0cb3fdc3f43fd3ff7332
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1597t⟩
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  decide +kernel
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 501531277
noncomputable def c1598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff4332c0f80c100c0cf0333033d
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1598t⟩
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  decide +kernel
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 504731277
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf8cc30ccb03e0cf8cc10cf4ccc00c0cf003043fd
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 511131277
noncomputable def c1600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff4332c0f80c100c0cf0333033d
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1600t⟩
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  decide +kernel
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 1730331297
noncomputable def c1601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf70c10cf733d3333ccc00c0cf0f3c00c1
noncomputable def c1601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03ff32330fcc30ccb332cff4ffdfff4f32
noncomputable def c1601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1601tl c1601tr
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1601t⟩
theorem c1601tl_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tl.values = true := by
  decide +kernel
theorem c1601tr_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601tr.values = true := by
  decide +kernel
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1601tl c1601tr (by decide +kernel) c1601tl_closed c1601tr_closed
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 20930331297
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff4332330c0c100c0cf0333033d
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 24770331297
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff4332330c0c100c0cf0333033d
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 4290331397
noncomputable def c1604tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304cccf333cf000c0c3033c0c0c
noncomputable def c1604tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f733d00f703d0cf4f3d
noncomputable def c1604tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1604tll c1604tlr
noncomputable def c1604trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c8f3203c83323ff4032c0cb332
noncomputable def c1604trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c30fcc3f00f330fcc3003cc0f
noncomputable def c1604tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1604trl c1604trr
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1604t⟩
theorem c1604tll_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tll.values = true := by
  decide +kernel
theorem c1604tlr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tlr.values = true := by
  decide +kernel
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1604tll c1604tlr (by decide +kernel) c1604tll_closed c1604tlr_closed
theorem c1604trl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trl.values = true := by
  decide +kernel
theorem c1604trr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604trr.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1604trl c1604trr (by decide +kernel) c1604trl_closed c1604trr_closed
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 17090331397
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f433df030ccc00c3c3033c00c1
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cc3ff0fccf20ff7c320ccbc03
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 459931457
noncomputable def c1606tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc30f3c3c33f0cf000c0c30f0c3cf0
noncomputable def c1606tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433dccf703d03070c100f7c3d
noncomputable def c1606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1606tll c1606tlr
noncomputable def c1606trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c1606trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30cc03330cc0eccc8f32fccbc0e
noncomputable def c1606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1606trl c1606trr
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1606t⟩
theorem c1606tll_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tll.values = true := by
  decide +kernel
theorem c1606tlr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tlr.values = true := by
  decide +kernel
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1606tll c1606tlr (by decide +kernel) c1606tll_closed c1606tlr_closed
theorem c1606trl_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606trl.values = true := by
  decide +kernel
theorem c1606trr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606trr.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1606trl c1606trr (by decide +kernel) c1606trl_closed c1606trr_closed
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 1) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 491931457
noncomputable def c1607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0040c130f7c3c00c3c3033c0cfc
noncomputable def c1607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc330fbc3ef00fc3233f7cfd0ff4332
noncomputable def c1607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1607tl c1607tr
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1607t⟩
theorem c1607tl_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tl.values = true := by
  decide +kernel
theorem c1607tr_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607tr.values = true := by
  decide +kernel
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1607tl c1607tr (by decide +kernel) c1607tl_closed c1607tr_closed
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 453531477
noncomputable def c1608tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcf0f30fcffc33f03fc303cf3c30f033c3c3000c303003c03f0
noncomputable def c1608tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f433dff073c13f04c3df3070c13307ffccff0ffc03043c1
noncomputable def c1608tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1608tll c1608tlr
noncomputable def c1608trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8c32f0cb3323ff43fdcff4cfd3cf7f3df3f7ffd
noncomputable def c1608trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc3330ffcef00fcc3f33bf0e333b30ef03830e3c38fce
noncomputable def c1608tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1608trl c1608trr
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1608t⟩
theorem c1608tll_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tll.values = true := by
  decide +kernel
theorem c1608tlr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tlr.values = true := by
  decide +kernel
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1608tll c1608tlr (by decide +kernel) c1608tll_closed c1608tlr_closed
theorem c1608trl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trl.values = true := by
  decide +kernel
theorem c1608trr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608trr.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1608trl c1608trr (by decide +kernel) c1608trl_closed c1608trr_closed
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 456731477
noncomputable def c1609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dc0040c130f7c3c00c3c3033c0cfc
noncomputable def c1609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ccbc0ef00cc3233f7cfd0ff7c32
noncomputable def c1609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1609tl c1609tr
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1609t⟩
theorem c1609tl_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tl.values = true := by
  decide +kernel
theorem c1609tr_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609tr.values = true := by
  decide +kernel
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1609tl c1609tr (by decide +kernel) c1609tl_closed c1609tr_closed
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 459931477
noncomputable def c1610tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc30f3c3c33f0cf000c0c30f0c3cf0
noncomputable def c1610tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d0cf733d3cf4c3dc30403dc0f7c3d
noncomputable def c1610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1610tll c1610tlr
noncomputable def c1610trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323ff7ffdc0c83fdc3f4cfdf3f73fd
noncomputable def c1610trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330fc0eccc8f32fcc8c03
noncomputable def c1610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1610trl c1610trr
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1610t⟩
theorem c1610tll_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tll.values = true := by
  decide +kernel
theorem c1610tlr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tlr.values = true := by
  decide +kernel
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1610tll c1610tlr (by decide +kernel) c1610tll_closed c1610tlr_closed
theorem c1610trl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trl.values = true := by
  decide +kernel
theorem c1610trr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610trr.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1610trl c1610trr (by decide +kernel) c1610trl_closed c1610trr_closed
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 463131477
noncomputable def c1611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33d30f7c3d0304c01f00403d33f0c3cf0f3c3000c0c3033c0001
noncomputable def c1611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00ccc3c00fc0e000cc03003bc320cc83fd33f7cfd00c8c0e
noncomputable def c1611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1611tl c1611tr
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1611t⟩
theorem c1611tl_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tl.values = true := by
  decide +kernel
theorem c1611tr_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611tr.values = true := by
  decide +kernel
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1611tl c1611tr (by decide +kernel) c1611tl_closed c1611tr_closed
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 469531477
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33f00c130f4c3c00c3c3033c3c3c
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330fc0ef00fc3233f7cfd0ff4332
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 472731477
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f7c3c00c3c3033c0cfc
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330fc0ef00fc3233f7cfd0ff4332
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 475931477
noncomputable def c1614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d030403d30f4c3cf0f3c3000c0c3033c0cfc
noncomputable def c1614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00ccc3303bc0e300fc320cc83fd33f7cfd00c800e
noncomputable def c1614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1614tl c1614tr
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1614t⟩
theorem c1614tl_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tl.values = true := by
  decide +kernel
theorem c1614tr_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614tr.values = true := by
  decide +kernel
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1614tl c1614tr (by decide +kernel) c1614tl_closed c1614tr_closed
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 485531477
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f7c3c00c3c3033c0cfc
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330fc3ef00fc3233f7cfd0ff4332
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 488731477
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e330c3fd0cc8c3ef0040c100c0cf033f033d
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 491931477
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f7c3c00c3c3033c0cfc
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330fc3ef00fc3233f7cfd0ff4332
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 495131477
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f7c3c00c3c3033c0cfc
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330fc3ef00fc3233f7cfd0ff4332
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 501531477
noncomputable def c1619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff4332f0f80c100c0cf033f033d
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1619t⟩
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  decide +kernel
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 504731477
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f7c3c00c3c3033c0cfc
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330fc3ef00fc3233f7cfd0ff4332
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 4290331497
noncomputable def c1621tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfc30f3c3c33f0cf000c0c30f0c3cf0
noncomputable def c1621tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf433dccf4c3dc30403dc0f7c3d
noncomputable def c1621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1621tll c1621tlr
noncomputable def c1621trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c1621trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccc3f30cc03ccc8f32fccbc03
noncomputable def c1621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1621trl c1621trr
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1621t⟩
theorem c1621tll_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tll.values = true := by
  decide +kernel
theorem c1621tlr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tlr.values = true := by
  decide +kernel
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1621tll c1621tlr (by decide +kernel) c1621tll_closed c1621tlr_closed
theorem c1621trl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621trl.values = true := by
  decide +kernel
theorem c1621trr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621trr.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1621trl c1621trr (by decide +kernel) c1621trl_closed c1621trr_closed
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 11970331497
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf403d00040c130f4c3cf0f3c3000c0c3033c0cfc
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff00ccc3003c332000c3fd33f7cfd00c8c03
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 17090331497
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f40c130f7c3c00c3c3033c0cfc
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc03330fc3233f7cfd0ff4332
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 24770331497
noncomputable def c1624tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f0f3c3fc3ff030f3f3033c3c3000c0c303cc3cf0
noncomputable def c1624tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf403d30f7c3dfff030133f3cfc3ff00c1
noncomputable def c1624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c1624tll c1624tlr
noncomputable def c1624trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ff030cc8c03f00cffdfff7cfd03f4cfd0ff4032
noncomputable def c1624trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffff0fc3ff30c3c33f0ff3f
noncomputable def c1624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c1624trl c1624trr
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1624t⟩
theorem c1624tll_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tll.values = true := by
  decide +kernel
theorem c1624tlr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tlr.values = true := by
  decide +kernel
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c1624tll c1624tlr (by decide +kernel) c1624tll_closed c1624tlr_closed
theorem c1624trl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624trl.values = true := by
  decide +kernel
theorem c1624trr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624trr.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c1624trl c1624trr (by decide +kernel) c1624trl_closed c1624trr_closed
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 459931577
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40c100f4c3c00c0c3033c0cfc
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c3ce300c00e0ff40320cc80ce
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 491931577
noncomputable def c1626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f433df0f0cfc00c3c3033c00c1
noncomputable def c1626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3f3f83fef00fc3e0ff7c320cc8cfe
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1626t⟩
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tl.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626tr.values = true := by
  decide +kernel
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 1) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 1739939217
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20c38cc3330433d00c30300304332
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 14539939217
noncomputable def c1628tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc304cc1f307c0100c3c3030040c1
noncomputable def c1628tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8cfdf3f4f3df0f433dccf7f3d
noncomputable def c1628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1628tll c1628tlr
noncomputable def c1628trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c800ec03bf320ccb3323cc80f2
noncomputable def c1628trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccc3f30ff0e0c3b30e3c38c03
noncomputable def c1628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1628trl c1628trr
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1628t⟩
theorem c1628tll_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tll.values = true := by
  decide +kernel
theorem c1628tlr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tlr.values = true := by
  decide +kernel
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1628tll c1628tlr (by decide +kernel) c1628tll_closed c1628tlr_closed
theorem c1628trl_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trl.values = true := by
  decide +kernel
theorem c1628trr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628trr.values = true := by
  decide +kernel
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1628trl c1628trr (by decide +kernel) c1628trl_closed c1628trr_closed
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 1) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 1771939217
noncomputable def c1629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc0f3cfbcf20cfbf3e0ccbcc10cf40c100c30303304cf2
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1629t⟩
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 1) c1629t.values = true := by
  decide +kernel
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 14571939217
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d0cf40c100c3c30f004cc1
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cfbc03330cc3ef0c833233cbc3e
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 1) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
noncomputable def c1631M : Machine 4 := unpackMachine4 1787939217
noncomputable def c1631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c33e0cc80f2330cfc10304cc1c3c0030c0c3330cfc033d
noncomputable def c1631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1631t⟩
theorem c1631t_closed : every (GhostNGram.checkLocal c1631M c1631S 1) c1631t.values = true := by
  decide +kernel
noncomputable def c1631 : VerifiedNonhalting4 := ⟨c1631M,
  GhostNGram.check_neverHalts c1631M c1631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1631t_closed)⟩
noncomputable def c1632M : Machine 4 := unpackMachine4 1736747217
noncomputable def c1632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc833d3cf7f3dc304cc100c30300307cc1
noncomputable def c1632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffc38cc3f30c30efcc8cf2f3c8f0e
noncomputable def c1632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1632tl c1632tr
noncomputable def c1632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1632t⟩
theorem c1632tl_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tl.values = true := by
  decide +kernel
theorem c1632tr_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632tr.values = true := by
  decide +kernel
theorem c1632t_closed : every (GhostNGram.checkLocal c1632M c1632S 1) c1632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1632tl c1632tr (by decide +kernel) c1632tl_closed c1632tr_closed
noncomputable def c1632 : VerifiedNonhalting4 := ⟨c1632M,
  GhostNGram.check_neverHalts c1632M c1632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1632t_closed)⟩
noncomputable def c1633M : Machine 4 := unpackMachine4 1739947217
noncomputable def c1633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbf3dccf4f3d0cc8cc1f3040c100c3030c30433d
noncomputable def c1633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ffc38cc3f30c30ecc38cf203cb0f2f3c8f0e
noncomputable def c1633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1633tl c1633tr
noncomputable def c1633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1633t⟩
theorem c1633tl_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tl.values = true := by
  decide +kernel
theorem c1633tr_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633tr.values = true := by
  decide +kernel
theorem c1633t_closed : every (GhostNGram.checkLocal c1633M c1633S 1) c1633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1633tl c1633tr (by decide +kernel) c1633tl_closed c1633tr_closed
noncomputable def c1633 : VerifiedNonhalting4 := ⟨c1633M,
  GhostNGram.check_neverHalts c1633M c1633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1633t_closed)⟩
noncomputable def c1634M : Machine 4 := unpackMachine4 1743147217
noncomputable def c1634tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78d4a93103ea000f085efa8003c210000352a4c4000006a79d00000000601f5400001800000000c804000294a79d
noncomputable def c1634tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bde01aa504007806a94103de01aa5040f7a94a9317bde352a4c4000294a931001ea52a4c5ef7a94a931
noncomputable def c1634tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66451712305) c1634tlll c1634tllr
noncomputable def c1634tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x190e080f7a9567d57bdea559f55ef78d567d57bde01d9f540078d567d503de3559f54007a9567d5
noncomputable def c1634tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa5498f80f78d5263e7bde35498f80000d5263e001e000eaa80078d4aaaa001ea52aaa80078d5263e
noncomputable def c1634tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43328386) c1634tlrl c1634tlrr
noncomputable def c1634tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66438260693) c1634tll c1634tlr
noncomputable def c1634trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bde01aab69ef78003ada03de01aab680f7807885603dea5498f9ef7a95263e001e01e2159ef78078856
noncomputable def c1634trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3ea01aacac00380035137bea000ecac0fa800040f7bde352ab680f7a94aada7bdea52ab69efa800040f
noncomputable def c1634trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66451712730) c1634trll c1634trlr
noncomputable def c1634trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe352952c0f6006a54b7bd801a952defaa94ab2b03ea352acadefa8d4ab2b03eaa52acac006006a54b
noncomputable def c1634trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7be0000d58def6294a54b03e0000d58c006294a54b03d8352952def60d4a54b000ea52952c0f6294a54b
noncomputable def c1634trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1624548683) c1634trrl c1634trrr
noncomputable def c1634tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128827820843) c1634trl c1634trr
noncomputable def c1634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2056595006) c1634tl c1634tr
noncomputable def c1634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x294a1a9401a80018000), (unpackWindows 6 3 5 0x1efa81f57bde07bc0078000), c1634t⟩
theorem c1634tlll_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tlll.values = true := by
  decide +kernel
theorem c1634tllr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tllr.values = true := by
  decide +kernel
theorem c1634tll_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66451712305) c1634tlll c1634tllr (by decide +kernel) c1634tlll_closed c1634tllr_closed
theorem c1634tlrl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tlrl.values = true := by
  decide +kernel
theorem c1634tlrr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tlrr.values = true := by
  decide +kernel
theorem c1634tlr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43328386) c1634tlrl c1634tlrr (by decide +kernel) c1634tlrl_closed c1634tlrr_closed
theorem c1634tl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66438260693) c1634tll c1634tlr (by decide +kernel) c1634tll_closed c1634tlr_closed
theorem c1634trll_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trll.values = true := by
  decide +kernel
theorem c1634trlr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trlr.values = true := by
  decide +kernel
theorem c1634trl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66451712730) c1634trll c1634trlr (by decide +kernel) c1634trll_closed c1634trlr_closed
theorem c1634trrl_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trrl.values = true := by
  decide +kernel
theorem c1634trrr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trrr.values = true := by
  decide +kernel
theorem c1634trr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1624548683) c1634trrl c1634trrr (by decide +kernel) c1634trrl_closed c1634trrr_closed
theorem c1634tr_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128827820843) c1634trl c1634trr (by decide +kernel) c1634trl_closed c1634trr_closed
theorem c1634t_closed : every (GhostNGram.checkLocal c1634M c1634S 2) c1634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2056595006) c1634tl c1634tr (by decide +kernel) c1634tl_closed c1634tr_closed
noncomputable def c1634 : VerifiedNonhalting4 := ⟨c1634M,
  GhostNGram.check_neverHalts c1634M c1634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1634t_closed)⟩
noncomputable def c1635M : Machine 4 := unpackMachine4 1752747217
noncomputable def c1635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf403320ccf7fc3d00cf4f33d0f0f7f0c1030f400c1000c3c0303c304fc3d
noncomputable def c1635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00ffc03cf0c3fcc3830c3fc30ff0f20cc3830f23cccbf3323c3c8f30e
noncomputable def c1635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1635tl c1635tr
noncomputable def c1635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1635t⟩
theorem c1635tl_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tl.values = true := by
  decide +kernel
theorem c1635tr_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635tr.values = true := by
  decide +kernel
theorem c1635t_closed : every (GhostNGram.checkLocal c1635M c1635S 2) c1635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1635tl c1635tr (by decide +kernel) c1635tl_closed c1635tr_closed
noncomputable def c1635 : VerifiedNonhalting4 := ⟨c1635M,
  GhostNGram.check_neverHalts c1635M c1635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1635t_closed)⟩
noncomputable def c1636M : Machine 4 := unpackMachine4 1755947217
noncomputable def c1636tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3de01a9f540005a1279d03ea000ec85efa8003b21000001a9e74000319279d00000000601f5400001800000000c804000419279d
noncomputable def c1636tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef7da127d57bdf0649f54007da127d503df6849f54007c1927d5001ec649f540f7b1927d57bdec649f540f7c1927d5
noncomputable def c1636tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022513621) c1636tlll c1636tllr
noncomputable def c1636tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x318c63e00016830e080078003aaa7bde000eaa8000318c38203de3b49f55ef78ed27d500000190e08000418c382
noncomputable def c1636tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf7da0c63e7bdf06318f80005a0c63e001f68318f8007c18c63e03dec6318f9ef7b18c63e000106318f80f7c18c63e
noncomputable def c1636tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2065221182) c1636tlrl c1636tlrr
noncomputable def c1636tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2028808149) c1636tll c1636tlr
noncomputable def c1636trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf7c18caca03dec632b29ef7b18caca001f0632b29ef78ed063e00003b418f80078ed063e03de3b418f8007b18caca
noncomputable def c1636trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780768567bde3b42b280f78076aca7bde01dab280078ed0aca001f6832b280f7da0caca7bdf6832b280f78ed0aca
noncomputable def c1636trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128090811082) c1636trll c1636trlr
noncomputable def c1636trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfac18c93303eac6324cdefab18c933000f06324cc00380035137bde01da1580fa800040f7bea000103c003b18c933
noncomputable def c1636trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1efa800355b7bea3b424cc0fa80769437bea01da50c0038ed0933000f68324cc0fada0c9337beb68324cc0fa8ed0933
noncomputable def c1636trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128896117043) c1636trrl c1636trrr
noncomputable def c1636tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66438260822) c1636trl c1636trr
noncomputable def c1636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128116500030) c1636tl c1636tr
noncomputable def c1636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d87685a0c8318c6300018000), (unpackWindows 6 3 5 0x1efa81f57bde07bc0078000), c1636t⟩
theorem c1636tlll_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tlll.values = true := by
  decide +kernel
theorem c1636tllr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tllr.values = true := by
  decide +kernel
theorem c1636tll_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022513621) c1636tlll c1636tllr (by decide +kernel) c1636tlll_closed c1636tllr_closed
theorem c1636tlrl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tlrl.values = true := by
  decide +kernel
theorem c1636tlrr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tlrr.values = true := by
  decide +kernel
theorem c1636tlr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2065221182) c1636tlrl c1636tlrr (by decide +kernel) c1636tlrl_closed c1636tlrr_closed
theorem c1636tl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2028808149) c1636tll c1636tlr (by decide +kernel) c1636tll_closed c1636tlr_closed
theorem c1636trll_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636trll.values = true := by
  decide +kernel
theorem c1636trlr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636trlr.values = true := by
  decide +kernel
theorem c1636trl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128090811082) c1636trll c1636trlr (by decide +kernel) c1636trll_closed c1636trlr_closed
theorem c1636trrl_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636trrl.values = true := by
  decide +kernel
theorem c1636trrr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636trrr.values = true := by
  decide +kernel
theorem c1636trr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128896117043) c1636trrl c1636trrr (by decide +kernel) c1636trrl_closed c1636trrr_closed
theorem c1636tr_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66438260822) c1636trl c1636trr (by decide +kernel) c1636trl_closed c1636trr_closed
theorem c1636t_closed : every (GhostNGram.checkLocal c1636M c1636S 2) c1636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128116500030) c1636tl c1636tr (by decide +kernel) c1636tl_closed c1636tr_closed
noncomputable def c1636 : VerifiedNonhalting4 := ⟨c1636M,
  GhostNGram.check_neverHalts c1636M c1636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1636t_closed)⟩
noncomputable def c1637M : Machine 4 := unpackMachine4 1759147217
noncomputable def c1637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3304f3c1f3fc000c13c307c0f0f33c00330000c3c03003cc3c3f0
noncomputable def c1637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3cff0f0f30cf00f0303c330e0fc3830f200cf403320f3c830c3
noncomputable def c1637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65473) c1637tl c1637tr
noncomputable def c1637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1637t⟩
theorem c1637tl_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tl.values = true := by
  decide +kernel
theorem c1637tr_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637tr.values = true := by
  decide +kernel
theorem c1637t_closed : every (GhostNGram.checkLocal c1637M c1637S 2) c1637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65473) c1637tl c1637tr (by decide +kernel) c1637tl_closed c1637tr_closed
noncomputable def c1637 : VerifiedNonhalting4 := ⟨c1637M,
  GhostNGram.check_neverHalts c1637M c1637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1637t_closed)⟩
noncomputable def c1638M : Machine 4 := unpackMachine4 1768747217
noncomputable def c1638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f03cf3e33c833efcfbcc10cf40c100c30303304332
noncomputable def c1638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1638t⟩
theorem c1638t_closed : every (GhostNGram.checkLocal c1638M c1638S 1) c1638t.values = true := by
  decide +kernel
noncomputable def c1638 : VerifiedNonhalting4 := ⟨c1638M,
  GhostNGram.check_neverHalts c1638M c1638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1638t_closed)⟩
noncomputable def c1639M : Machine 4 := unpackMachine4 1771947217
noncomputable def c1639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc0f3cfbcf20cfbf3e0ccbcc10cf40c100c30303304cf2
noncomputable def c1639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1639t⟩
theorem c1639t_closed : every (GhostNGram.checkLocal c1639M c1639S 1) c1639t.values = true := by
  decide +kernel
noncomputable def c1639 : VerifiedNonhalting4 := ⟨c1639M,
  GhostNGram.check_neverHalts c1639M c1639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1639t_closed)⟩
noncomputable def c1640M : Machine 4 := unpackMachine4 1775147217
noncomputable def c1640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4cc100c30300307cc1
noncomputable def c1640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccc3f30cf3e33cbcf20cfbf3e
noncomputable def c1640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1640tl c1640tr
noncomputable def c1640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1640t⟩
theorem c1640tl_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tl.values = true := by
  decide +kernel
theorem c1640tr_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640tr.values = true := by
  decide +kernel
theorem c1640t_closed : every (GhostNGram.checkLocal c1640M c1640S 1) c1640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1640tl c1640tr (by decide +kernel) c1640tl_closed c1640tr_closed
noncomputable def c1640 : VerifiedNonhalting4 := ⟨c1640M,
  GhostNGram.check_neverHalts c1640M c1640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1640t_closed)⟩
noncomputable def c1641M : Machine 4 := unpackMachine4 1784747217
noncomputable def c1641t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c33c03c03320c3c8333e3c304033d000c3c030003040cfd
noncomputable def c1641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1641t⟩
theorem c1641t_closed : every (GhostNGram.checkLocal c1641M c1641S 2) c1641t.values = true := by
  decide +kernel
noncomputable def c1641 : VerifiedNonhalting4 := ⟨c1641M,
  GhostNGram.check_neverHalts c1641M c1641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1641t_closed)⟩
noncomputable def c1642M : Machine 4 := unpackMachine4 3010347217
noncomputable def c1642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f03ccf2f0c8332f00fc3d0cf40c100c300130f4c32
noncomputable def c1642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1642t⟩
theorem c1642t_closed : every (GhostNGram.checkLocal c1642M c1642S 1) c1642t.values = true := by
  decide +kernel
noncomputable def c1642 : VerifiedNonhalting4 := ⟨c1642M,
  GhostNGram.check_neverHalts c1642M c1642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1642t_closed)⟩
noncomputable def c1643M : Machine 4 := unpackMachine4 4290347217
noncomputable def c1643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf70320cf733d3cf703d30f70c100c00c100f7c3d
noncomputable def c1643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc0f300fc03330ff3233cb332f0c83323ccbcf2
noncomputable def c1643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1643tl c1643tr
noncomputable def c1643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1643t⟩
theorem c1643tl_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tl.values = true := by
  decide +kernel
theorem c1643tr_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643tr.values = true := by
  decide +kernel
theorem c1643t_closed : every (GhostNGram.checkLocal c1643M c1643S 1) c1643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1643tl c1643tr (by decide +kernel) c1643tl_closed c1643tr_closed
noncomputable def c1643 : VerifiedNonhalting4 := ⟨c1643M,
  GhostNGram.check_neverHalts c1643M c1643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1643t_closed)⟩
noncomputable def c1644M : Machine 4 := unpackMachine4 5605547217
noncomputable def c1644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd030433d03f4c0100c0c30f0c3c01
noncomputable def c1644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003330cc3e0cc8cf200fbc3e
noncomputable def c1644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1644tl c1644tr
noncomputable def c1644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1644t⟩
theorem c1644tl_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tl.values = true := by
  decide +kernel
theorem c1644tr_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644tr.values = true := by
  decide +kernel
theorem c1644t_closed : every (GhostNGram.checkLocal c1644M c1644S 1) c1644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1644tl c1644tr (by decide +kernel) c1644tl_closed c1644tr_closed
noncomputable def c1644 : VerifiedNonhalting4 := ⟨c1644M,
  GhostNGram.check_neverHalts c1644M c1644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1644t_closed)⟩
noncomputable def c1645M : Machine 4 := unpackMachine4 8130347337
noncomputable def c1645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0cc8cf2330c0c100c000c303033d
noncomputable def c1645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1645t⟩
theorem c1645t_closed : every (GhostNGram.checkLocal c1645M c1645S 1) c1645t.values = true := by
  decide +kernel
noncomputable def c1645 : VerifiedNonhalting4 := ⟨c1645M,
  GhostNGram.check_neverHalts c1645M c1645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1645t_closed)⟩
noncomputable def c1646M : Machine 4 := unpackMachine4 8130347357
noncomputable def c1646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00ccc30cc8c32f0c8cf2f0f403d30f7c0c00c0c0c030433d
noncomputable def c1646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1646t⟩
theorem c1646t_closed : every (GhostNGram.checkLocal c1646M c1646S 1) c1646t.values = true := by
  decide +kernel
noncomputable def c1646 : VerifiedNonhalting4 := ⟨c1646M,
  GhostNGram.check_neverHalts c1646M c1646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1646t_closed)⟩
noncomputable def c1647M : Machine 4 := unpackMachine4 8130347397
noncomputable def c1647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c8cc3003c33d00c0c0c0304332
noncomputable def c1647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1647t⟩
theorem c1647t_closed : every (GhostNGram.checkLocal c1647M c1647S 1) c1647t.values = true := by
  decide +kernel
noncomputable def c1647 : VerifiedNonhalting4 := ⟨c1647M,
  GhostNGram.check_neverHalts c1647M c1647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1647t_closed)⟩
noncomputable def c1648M : Machine 4 := unpackMachine4 8130347537
noncomputable def c1648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40c10f04f3c00c03f030f00fc
noncomputable def c1648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cfc333c8ff2330fc0f
noncomputable def c1648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1648tl c1648tr
noncomputable def c1648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1648t⟩
theorem c1648tl_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tl.values = true := by
  decide +kernel
theorem c1648tr_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648tr.values = true := by
  decide +kernel
theorem c1648t_closed : every (GhostNGram.checkLocal c1648M c1648S 1) c1648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1648tl c1648tr (by decide +kernel) c1648tl_closed c1648tr_closed
noncomputable def c1648 : VerifiedNonhalting4 := ⟨c1648M,
  GhostNGram.check_neverHalts c1648M c1648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1648t_closed)⟩
noncomputable def c1649M : Machine 4 := unpackMachine4 8130347597
noncomputable def c1649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f033ccf2330fc0f030433d00c033030f0332
noncomputable def c1649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1649t⟩
theorem c1649t_closed : every (GhostNGram.checkLocal c1649M c1649S 1) c1649t.values = true := by
  decide +kernel
noncomputable def c1649 : VerifiedNonhalting4 := ⟨c1649M,
  GhostNGram.check_neverHalts c1649M c1649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1649t_closed)⟩
noncomputable def c1650M : Machine 4 := unpackMachine4 10725547217
noncomputable def c1650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fc0f33c8c3ef0f8cfdf3f40c100c3c300cf4332
noncomputable def c1650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1650t⟩
theorem c1650t_closed : every (GhostNGram.checkLocal c1650M c1650S 1) c1650t.values = true := by
  decide +kernel
noncomputable def c1650 : VerifiedNonhalting4 := ⟨c1650M,
  GhostNGram.check_neverHalts c1650M c1650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1650t_closed)⟩
noncomputable def c1651M : Machine 4 := unpackMachine4 11970347217
noncomputable def c1651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0f433d00c803d00c00010304c3d
noncomputable def c1651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f330c00f303cc030cc8cf2000fc03
noncomputable def c1651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1651tl c1651tr
noncomputable def c1651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1651t⟩
theorem c1651tl_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tl.values = true := by
  decide +kernel
theorem c1651tr_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651tr.values = true := by
  decide +kernel
theorem c1651t_closed : every (GhostNGram.checkLocal c1651M c1651S 1) c1651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1651tl c1651tr (by decide +kernel) c1651tl_closed c1651tr_closed
noncomputable def c1651 : VerifiedNonhalting4 := ⟨c1651M,
  GhostNGram.check_neverHalts c1651M c1651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1651t_closed)⟩
noncomputable def c1652M : Machine 4 := unpackMachine4 14536747217
noncomputable def c1652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3d0cf40c100c3c30c004c3d
noncomputable def c1652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc03330ccf230cbc320ccbc0e
noncomputable def c1652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1652tl c1652tr
noncomputable def c1652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1652t⟩
theorem c1652tl_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tl.values = true := by
  decide +kernel
theorem c1652tr_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652tr.values = true := by
  decide +kernel
theorem c1652t_closed : every (GhostNGram.checkLocal c1652M c1652S 1) c1652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1652tl c1652tr (by decide +kernel) c1652tl_closed c1652tr_closed
noncomputable def c1652 : VerifiedNonhalting4 := ⟨c1652M,
  GhostNGram.check_neverHalts c1652M c1652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1652t_closed)⟩
noncomputable def c1653M : Machine 4 := unpackMachine4 14539947217
noncomputable def c1653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd3cf433dccf7f3d30f403dc0f40c100c3c30c307c3d
noncomputable def c1653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30fc3ff00fc0e300ccc333c8f32fcc833230cbc32cccbcf2
noncomputable def c1653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1653tl c1653tr
noncomputable def c1653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1653t⟩
theorem c1653tl_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tl.values = true := by
  decide +kernel
theorem c1653tr_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653tr.values = true := by
  decide +kernel
theorem c1653t_closed : every (GhostNGram.checkLocal c1653M c1653S 1) c1653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1653tl c1653tr (by decide +kernel) c1653tl_closed c1653tr_closed
noncomputable def c1653 : VerifiedNonhalting4 := ⟨c1653M,
  GhostNGram.check_neverHalts c1653M c1653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1653t_closed)⟩
noncomputable def c1654M : Machine 4 := unpackMachine4 14543147217
noncomputable def c1654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd00c833d30f7c3d33f7c01030400100c3c30300403d
noncomputable def c1654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fc3fc00cc03f00cc0ef038cf2f0c83320038003
noncomputable def c1654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1654tl c1654tr
noncomputable def c1654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1654t⟩
theorem c1654tl_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tl.values = true := by
  decide +kernel
theorem c1654tr_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654tr.values = true := by
  decide +kernel
theorem c1654t_closed : every (GhostNGram.checkLocal c1654M c1654S 1) c1654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1654tl c1654tr (by decide +kernel) c1654tl_closed c1654tr_closed
noncomputable def c1654 : VerifiedNonhalting4 := ⟨c1654M,
  GhostNGram.check_neverHalts c1654M c1654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1654t_closed)⟩
noncomputable def c1655M : Machine 4 := unpackMachine4 14552747217
noncomputable def c1655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00ccc333cbc320ccbc0e33f7c3d0cf40c100c3c3030f7cfd
noncomputable def c1655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1655t⟩
theorem c1655t_closed : every (GhostNGram.checkLocal c1655M c1655S 1) c1655t.values = true := by
  decide +kernel
noncomputable def c1655 : VerifiedNonhalting4 := ⟨c1655M,
  GhostNGram.check_neverHalts c1655M c1655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1655t_closed)⟩
noncomputable def c1656M : Machine 4 := unpackMachine4 14555947217
noncomputable def c1656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc833d33f7cfd00f4c3d00c3c300307c3d
noncomputable def c1656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc03f00ccc30038c0ef0c833233cbc0e
noncomputable def c1656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1656tl c1656tr
noncomputable def c1656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1656t⟩
theorem c1656tl_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tl.values = true := by
  decide +kernel
theorem c1656tr_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656tr.values = true := by
  decide +kernel
theorem c1656t_closed : every (GhostNGram.checkLocal c1656M c1656S 1) c1656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1656tl c1656tr (by decide +kernel) c1656tl_closed c1656tr_closed
noncomputable def c1656 : VerifiedNonhalting4 := ⟨c1656M,
  GhostNGram.check_neverHalts c1656M c1656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1656t_closed)⟩
noncomputable def c1657M : Machine 4 := unpackMachine4 14559147217
noncomputable def c1657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33cbc0e330ccfdf3f40c100c3c300cf4332
noncomputable def c1657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1657t⟩
theorem c1657t_closed : every (GhostNGram.checkLocal c1657M c1657S 1) c1657t.values = true := by
  decide +kernel
noncomputable def c1657 : VerifiedNonhalting4 := ⟨c1657M,
  GhostNGram.check_neverHalts c1657M c1657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1657t_closed)⟩
noncomputable def c1658M : Machine 4 := unpackMachine4 14565547217
noncomputable def c1658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0fc33233cbc3e0cf4cfd00c3c300307cfd
noncomputable def c1658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1658t⟩
theorem c1658t_closed : every (GhostNGram.checkLocal c1658M c1658S 1) c1658t.values = true := by
  decide +kernel
noncomputable def c1658 : VerifiedNonhalting4 := ⟨c1658M,
  GhostNGram.check_neverHalts c1658M c1658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1658t_closed)⟩
noncomputable def c1659M : Machine 4 := unpackMachine4 14568747217
noncomputable def c1659t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f0fcc3e0cc8cf2f0f833d33f7c0100c3c300307cfd
noncomputable def c1659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1659t⟩
theorem c1659t_closed : every (GhostNGram.checkLocal c1659M c1659S 1) c1659t.values = true := by
  decide +kernel
noncomputable def c1659 : VerifiedNonhalting4 := ⟨c1659M,
  GhostNGram.check_neverHalts c1659M c1659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1659t_closed)⟩
noncomputable def c1660M : Machine 4 := unpackMachine4 14571947217
noncomputable def c1660t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00ccc333cbc320ccbc3e33f7c3d0cf40c100c3c3030f7cfd
noncomputable def c1660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1660t⟩
theorem c1660t_closed : every (GhostNGram.checkLocal c1660M c1660S 1) c1660t.values = true := by
  decide +kernel
noncomputable def c1660 : VerifiedNonhalting4 := ⟨c1660M,
  GhostNGram.check_neverHalts c1660M c1660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1660t_closed)⟩
noncomputable def c1661M : Machine 4 := unpackMachine4 14575147217
noncomputable def c1661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00ccc333cbc320ccbc3e33f7c3d0cf40c100c3c3030f7cfd
noncomputable def c1661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1661t⟩
theorem c1661t_closed : every (GhostNGram.checkLocal c1661M c1661S 1) c1661t.values = true := by
  decide +kernel
noncomputable def c1661 : VerifiedNonhalting4 := ⟨c1661M,
  GhostNGram.check_neverHalts c1661M c1661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1661t_closed)⟩
noncomputable def c1662M : Machine 4 := unpackMachine4 14584747217
noncomputable def c1662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0fc33233cbc3e0cf4cfd00c3c300307cfd
noncomputable def c1662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1662t⟩
theorem c1662t_closed : every (GhostNGram.checkLocal c1662M c1662S 1) c1662t.values = true := by
  decide +kernel
noncomputable def c1662 : VerifiedNonhalting4 := ⟨c1662M,
  GhostNGram.check_neverHalts c1662M c1662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1662t_closed)⟩
noncomputable def c1663M : Machine 4 := unpackMachine4 15845547217
noncomputable def c1663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f0fcc3e0cc8cf2f0f833d33f7c0100c3c300307cfd
noncomputable def c1663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1663t⟩
theorem c1663t_closed : every (GhostNGram.checkLocal c1663M c1663S 1) c1663t.values = true := by
  decide +kernel
noncomputable def c1663 : VerifiedNonhalting4 := ⟨c1663M,
  GhostNGram.check_neverHalts c1663M c1663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1663t_closed)⟩
noncomputable def c1664M : Machine 4 := unpackMachine4 17090347217
noncomputable def c1664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0fc33233cbc03f0f433d00c00c130f7c32
noncomputable def c1664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1664t⟩
theorem c1664t_closed : every (GhostNGram.checkLocal c1664M c1664S 1) c1664t.values = true := by
  decide +kernel
noncomputable def c1664 : VerifiedNonhalting4 := ⟨c1664M,
  GhostNGram.check_neverHalts c1664M c1664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1664t_closed)⟩
noncomputable def c1665M : Machine 4 := unpackMachine4 20930347237
noncomputable def c1665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dc30433dccf7ccc00c300c33300c1
noncomputable def c1665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3c8cc3f30ff320ccb3323cc8cf2
noncomputable def c1665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1665tl c1665tr
noncomputable def c1665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1665t⟩
theorem c1665tl_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tl.values = true := by
  decide +kernel
theorem c1665tr_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665tr.values = true := by
  decide +kernel
theorem c1665t_closed : every (GhostNGram.checkLocal c1665M c1665S 1) c1665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1665tl c1665tr (by decide +kernel) c1665tl_closed c1665tr_closed
noncomputable def c1665 : VerifiedNonhalting4 := ⟨c1665M,
  GhostNGram.check_neverHalts c1665M c1665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1665t_closed)⟩
noncomputable def c1666M : Machine 4 := unpackMachine4 20930347257
noncomputable def c1666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df0f433dccf70c1c0f7ccc00c0ccc0304c3d
noncomputable def c1666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f0ffcf2f00ccc33ccbf32f0c8332ccc8cf2
noncomputable def c1666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1666tl c1666tr
noncomputable def c1666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1666t⟩
theorem c1666tl_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tl.values = true := by
  decide +kernel
theorem c1666tr_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666tr.values = true := by
  decide +kernel
theorem c1666t_closed : every (GhostNGram.checkLocal c1666M c1666S 1) c1666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1666tl c1666tr (by decide +kernel) c1666tl_closed c1666tr_closed
noncomputable def c1666 : VerifiedNonhalting4 := ⟨c1666M,
  GhostNGram.check_neverHalts c1666M c1666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1666t_closed)⟩
noncomputable def c1667M : Machine 4 := unpackMachine4 20930347337
noncomputable def c1667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfccf2330fc3f030433d00c030c3330332
noncomputable def c1667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1667t⟩
theorem c1667t_closed : every (GhostNGram.checkLocal c1667M c1667S 1) c1667t.values = true := by
  decide +kernel
noncomputable def c1667 : VerifiedNonhalting4 := ⟨c1667M,
  GhostNGram.check_neverHalts c1667M c1667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1667t_closed)⟩
noncomputable def c1668M : Machine 4 := unpackMachine4 20930347357
noncomputable def c1668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fccf2330c33d00c0ccc0304332
noncomputable def c1668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1668t⟩
theorem c1668t_closed : every (GhostNGram.checkLocal c1668M c1668S 1) c1668t.values = true := by
  decide +kernel
noncomputable def c1668 : VerifiedNonhalting4 := ⟨c1668M,
  GhostNGram.check_neverHalts c1668M c1668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1668t_closed)⟩
noncomputable def c1669M : Machine 4 := unpackMachine4 20930347397
noncomputable def c1669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83c10cf4fcc00c00f033300c1
noncomputable def c1669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f3fc8cc33f0c33f
noncomputable def c1669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1669tl c1669tr
noncomputable def c1669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1669t⟩
theorem c1669tl_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tl.values = true := by
  decide +kernel
theorem c1669tr_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669tr.values = true := by
  decide +kernel
theorem c1669t_closed : every (GhostNGram.checkLocal c1669M c1669S 1) c1669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1669tl c1669tr (by decide +kernel) c1669tl_closed c1669tr_closed
noncomputable def c1669 : VerifiedNonhalting4 := ⟨c1669M,
  GhostNGram.check_neverHalts c1669M c1669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1669t_closed)⟩
noncomputable def c1670M : Machine 4 := unpackMachine4 20930347457
noncomputable def c1670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f0fccf2f0c8332f00cc3df0f7cfc00c0cfc030433d
noncomputable def c1670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1670t⟩
theorem c1670t_closed : every (GhostNGram.checkLocal c1670M c1670S 1) c1670t.values = true := by
  decide +kernel
noncomputable def c1670 : VerifiedNonhalting4 := ⟨c1670M,
  GhostNGram.check_neverHalts c1670M c1670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1670t_closed)⟩
noncomputable def c1671M : Machine 4 := unpackMachine4 20930347537
noncomputable def c1671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccc333c8ff23f0c33d03043c10ff00300fc0cfc3ff0332
noncomputable def c1671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1671t⟩
theorem c1671t_closed : every (GhostNGram.checkLocal c1671M c1671S 1) c1671t.values = true := by
  decide +kernel
noncomputable def c1671 : VerifiedNonhalting4 := ⟨c1671M,
  GhostNGram.check_neverHalts c1671M c1671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1671t_closed)⟩
noncomputable def c1672M : Machine 4 := unpackMachine4 20930347597
noncomputable def c1672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffcfc33fc8cc3f0fc3320f0433d3ff00300fc0cfc0304cf2
noncomputable def c1672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1672t⟩
theorem c1672t_closed : every (GhostNGram.checkLocal c1672M c1672S 1) c1672t.values = true := by
  decide +kernel
noncomputable def c1672 : VerifiedNonhalting4 := ⟨c1672M,
  GhostNGram.check_neverHalts c1672M c1672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1672t_closed)⟩
noncomputable def c1673M : Machine 4 := unpackMachine4 22245547217
noncomputable def c1673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f0fc33233cbc3e0cf4cfd00c3c300307cfd
noncomputable def c1673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1673t⟩
theorem c1673t_closed : every (GhostNGram.checkLocal c1673M c1673S 1) c1673t.values = true := by
  decide +kernel
noncomputable def c1673 : VerifiedNonhalting4 := ⟨c1673M,
  GhostNGram.check_neverHalts c1673M c1673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1673t_closed)⟩
noncomputable def c1674M : Machine 4 := unpackMachine4 24770347217
noncomputable def c1674tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d00c03010304c3d
noncomputable def c1674tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233c833200c8c32f0c8f32
noncomputable def c1674tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1674tll c1674tlr
noncomputable def c1674trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3f30cf03ffc8c03f00ff03
noncomputable def c1674trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffff0fc3ffcffcff
noncomputable def c1674tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c1674trl c1674trr
noncomputable def c1674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1674tl c1674tr
noncomputable def c1674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1674t⟩
theorem c1674tll_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tll.values = true := by
  decide +kernel
theorem c1674tlr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tlr.values = true := by
  decide +kernel
theorem c1674tl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1674tll c1674tlr (by decide +kernel) c1674tll_closed c1674tlr_closed
theorem c1674trl_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674trl.values = true := by
  decide +kernel
theorem c1674trr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674trr.values = true := by
  decide +kernel
theorem c1674tr_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c1674trl c1674trr (by decide +kernel) c1674trl_closed c1674trr_closed
theorem c1674t_closed : every (GhostNGram.checkLocal c1674M c1674S 1) c1674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1674tl c1674tr (by decide +kernel) c1674tl_closed c1674tr_closed
noncomputable def c1674 : VerifiedNonhalting4 := ⟨c1674M,
  GhostNGram.check_neverHalts c1674M c1674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1674t_closed)⟩
noncomputable def c1675M : Machine 4 := unpackMachine4 1733587217
noncomputable def c1675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc10fc33f003040f000c3030ccc30f0
noncomputable def c1675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330cfc3303c0f23f0433d0cc830e
noncomputable def c1675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1675tl c1675tr
noncomputable def c1675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1675t⟩
theorem c1675tl_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tl.values = true := by
  decide +kernel
theorem c1675tr_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675tr.values = true := by
  decide +kernel
theorem c1675t_closed : every (GhostNGram.checkLocal c1675M c1675S 1) c1675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1675tl c1675tr (by decide +kernel) c1675tl_closed c1675tr_closed
noncomputable def c1675 : VerifiedNonhalting4 := ⟨c1675M,
  GhostNGram.check_neverHalts c1675M c1675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1675t_closed)⟩
noncomputable def c1676M : Machine 4 := unpackMachine4 1736787217
noncomputable def c1676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf040c133070f000c3030ccc33f0
noncomputable def c1676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303c30e0cf433203c8cc3
noncomputable def c1676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1676tl c1676tr
noncomputable def c1676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1676t⟩
theorem c1676tl_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tl.values = true := by
  decide +kernel
theorem c1676tr_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676tr.values = true := by
  decide +kernel
theorem c1676t_closed : every (GhostNGram.checkLocal c1676M c1676S 1) c1676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1676tl c1676tr (by decide +kernel) c1676tl_closed c1676tr_closed
noncomputable def c1676 : VerifiedNonhalting4 := ⟨c1676M,
  GhostNGram.check_neverHalts c1676M c1676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1676t_closed)⟩
noncomputable def c1677M : Machine 4 := unpackMachine4 1743187217
noncomputable def c1677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf40c13304fc1c3c33f000c3030ccc0301
noncomputable def c1677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ccc30f0cfc3300cf030cc80f20c380c3
noncomputable def c1677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1677tl c1677tr
noncomputable def c1677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1677t⟩
theorem c1677tl_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tl.values = true := by
  decide +kernel
theorem c1677tr_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677tr.values = true := by
  decide +kernel
theorem c1677t_closed : every (GhostNGram.checkLocal c1677M c1677S 1) c1677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1677tl c1677tr (by decide +kernel) c1677tl_closed c1677tr_closed
noncomputable def c1677 : VerifiedNonhalting4 := ⟨c1677M,
  GhostNGram.check_neverHalts c1677M c1677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1677t_closed)⟩
noncomputable def c1678M : Machine 4 := unpackMachine4 1749587217
noncomputable def c1678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c30e0cc80f2330cfc10304cc1c3c0030c0c3330cfc033d
noncomputable def c1678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1678t⟩
theorem c1678t_closed : every (GhostNGram.checkLocal c1678M c1678S 1) c1678t.values = true := by
  decide +kernel
noncomputable def c1678 : VerifiedNonhalting4 := ⟨c1678M,
  GhostNGram.check_neverHalts c1678M c1678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1678t_closed)⟩
noncomputable def c1679M : Machine 4 := unpackMachine4 1752787217
noncomputable def c1679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40c13304fc1c3c33f000c3030ccc0001
noncomputable def c1679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccc33f0cc0f0c38c0300c833203c8f03
noncomputable def c1679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1679tl c1679tr
noncomputable def c1679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1679t⟩
theorem c1679tl_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tl.values = true := by
  decide +kernel
theorem c1679tr_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679tr.values = true := by
  decide +kernel
theorem c1679t_closed : every (GhostNGram.checkLocal c1679M c1679S 1) c1679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1679tl c1679tr (by decide +kernel) c1679tl_closed c1679tr_closed
noncomputable def c1679 : VerifiedNonhalting4 := ⟨c1679M,
  GhostNGram.check_neverHalts c1679M c1679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1679t_closed)⟩
noncomputable def c1680M : Machine 4 := unpackMachine4 1755987217
noncomputable def c1680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4cc13f0403dc3c33f000c3030ccc00c1
noncomputable def c1680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330cfc3303cc030cc80f20c38f03
noncomputable def c1680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1680tl c1680tr
noncomputable def c1680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1680t⟩
theorem c1680tl_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tl.values = true := by
  decide +kernel
theorem c1680tr_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680tr.values = true := by
  decide +kernel
theorem c1680t_closed : every (GhostNGram.checkLocal c1680M c1680S 1) c1680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1680tl c1680tr (by decide +kernel) c1680tl_closed c1680tr_closed
noncomputable def c1680 : VerifiedNonhalting4 := ⟨c1680M,
  GhostNGram.check_neverHalts c1680M c1680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1680t_closed)⟩
noncomputable def c1681M : Machine 4 := unpackMachine4 1759187217
noncomputable def c1681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf40c13304fc1c3c33f000c3030ccc0001
noncomputable def c1681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccc33f0cc0f000cc030cc80f20c38f03
noncomputable def c1681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1681tl c1681tr
noncomputable def c1681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1681t⟩
theorem c1681tl_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tl.values = true := by
  decide +kernel
theorem c1681tr_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681tr.values = true := by
  decide +kernel
theorem c1681t_closed : every (GhostNGram.checkLocal c1681M c1681S 1) c1681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1681tl c1681tr (by decide +kernel) c1681tl_closed c1681tr_closed
noncomputable def c1681 : VerifiedNonhalting4 := ⟨c1681M,
  GhostNGram.check_neverHalts c1681M c1681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1681t_closed)⟩
noncomputable def c1682M : Machine 4 := unpackMachine4 1768787217
noncomputable def c1682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c33e0cc80f2330cfc10304cc1c3c0030c0c3330cfc033d
noncomputable def c1682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1682t⟩
theorem c1682t_closed : every (GhostNGram.checkLocal c1682M c1682S 1) c1682t.values = true := by
  decide +kernel
noncomputable def c1682 : VerifiedNonhalting4 := ⟨c1682M,
  GhostNGram.check_neverHalts c1682M c1682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1682t_closed)⟩
noncomputable def c1683M : Machine 4 := unpackMachine4 1775187217
noncomputable def c1683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c33e0cc80f2330cfc10304cc1c3c0030c0c3330cfc033d
noncomputable def c1683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1683t⟩
theorem c1683t_closed : every (GhostNGram.checkLocal c1683M c1683S 1) c1683t.values = true := by
  decide +kernel
noncomputable def c1683 : VerifiedNonhalting4 := ⟨c1683M,
  GhostNGram.check_neverHalts c1683M c1683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1683t_closed)⟩
noncomputable def c1684M : Machine 4 := unpackMachine4 1781587217
noncomputable def c1684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1cfc00c133040f000c3030ccc30f0
noncomputable def c1684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303c33e0cf433203c8cc3
noncomputable def c1684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1684tl c1684tr
noncomputable def c1684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1684t⟩
theorem c1684tl_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tl.values = true := by
  decide +kernel
theorem c1684tr_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684tr.values = true := by
  decide +kernel
theorem c1684t_closed : every (GhostNGram.checkLocal c1684M c1684S 1) c1684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1684tl c1684tr (by decide +kernel) c1684tl_closed c1684tr_closed
noncomputable def c1684 : VerifiedNonhalting4 := ⟨c1684M,
  GhostNGram.check_neverHalts c1684M c1684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1684t_closed)⟩
noncomputable def c1685M : Machine 4 := unpackMachine4 1784787217
noncomputable def c1685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c33e0cc80f2330cfc10304cc1c3c0030c0c3330cfc033d
noncomputable def c1685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1685t⟩
theorem c1685t_closed : every (GhostNGram.checkLocal c1685M c1685S 1) c1685t.values = true := by
  decide +kernel
noncomputable def c1685 : VerifiedNonhalting4 := ⟨c1685M,
  GhostNGram.check_neverHalts c1685M c1685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1685t_closed)⟩
noncomputable def c1686M : Machine 4 := unpackMachine4 1787987217
noncomputable def c1686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3cfc3303c33e0cc80f2330cfc10304cc1c3c0030c0c3330cfc033d
noncomputable def c1686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1686t⟩
theorem c1686t_closed : every (GhostNGram.checkLocal c1686M c1686S 1) c1686t.values = true := by
  decide +kernel
noncomputable def c1686 : VerifiedNonhalting4 := ⟨c1686M,
  GhostNGram.check_neverHalts c1686M c1686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1686t_closed)⟩
noncomputable def c1687M : Machine 4 := unpackMachine4 1791187217
noncomputable def c1687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d0cf40c13304fc1c3c33f000c3030ccc0301
noncomputable def c1687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccc33f0cc0f300cf030cc80f20cf80c3
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1687t⟩
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  decide +kernel
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 3029587217
noncomputable def c1688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8c3d0cf4f3dcc040c100c0330c0070c1
noncomputable def c1688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330fcc3303fc033cc80f2033bf03
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1688t⟩
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tl.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688tr.values = true := by
  decide +kernel
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 1) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 3061587217
noncomputable def c1689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf4c32cf04c3d0cf40c1c30700100c03f0cc043c1
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3fcc33f0ffc3f00ff033cc80f203f8cc3
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1689t⟩
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  decide +kernel
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 4290387217
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cbc03200cc8c0f2f00f4033d000c000c1300f4c032
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fcc03cf00ffc03f30033c3cbf0f2033c830c3
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 5573587217
noncomputable def c1691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f330cc0fcc0c00ec00f0c30cc80c10cf4c0100c03303c040f2
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1691t⟩
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 1) c1691t.values = true := by
  decide +kernel
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 5589587217
noncomputable def c1692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc30f003cc0ccc303c833d0cc8f0100c0c01030400e
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1692t⟩
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 1) c1692t.values = true := by
  decide +kernel
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 5621587217
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20f0433d0cc8f0100c00f030040c1
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cfc3303ccc3c00f303c30f3c3
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 1) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 14539987217
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc830fd0cff4003200304003d000c0f0303c3c0033d
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f0c00c30c30c0fc03ce033c8000e003380fce
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 2 3 2 0xc0), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 14549587217
noncomputable def c1695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf7ff00307f3000c3c300cc3cf0
noncomputable def c1695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fc3ce3ff433203c8cc3
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1695t⟩
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tl.values = true := by
  decide +kernel
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695tr.values = true := by
  decide +kernel
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 1) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
