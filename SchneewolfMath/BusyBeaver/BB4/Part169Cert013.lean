import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c560M : Machine 4 := unpackMachine4 20619117217
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8899fbba90000000ca0400019fb6150170000266637500cfde00000000060000280cfde04454033f782f7500cfde0
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56260000c0805500003022e260000c0a2ac00009d18dee67eeea6f7b99fbba9001067ee2c6eac00009d1
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1175640325033) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8dee033d5b808880cf56e446e033d5ba3750006e3e8ab8000286aeae0000a1a4454001b8faf750006e3e
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd400531cd1150014c738dd400531ce2ac00067cf0000fdb100c0028006c2b01700019f3eeac00067cf
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968034670) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x33f6033c0030000), (unpackWindows 13 3 5 0x5d588ab002e2f7bc6f7446e0446f7546ea445400200028000), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1175640325033) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968034670) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 20619149217
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdffc43fdcfc70f10fc4ff1c0c7cf000c70f000c00f033c00f1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f300c003c00fc03333b00e303b002fff4002300bcce
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 20619173217
noncomputable def c562tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19b9595ad50033736000000032810001958ca050e400cdcd800000000600000372b180000a0337361d5400cdcd8
noncomputable def c562tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11688000302aa2c000232405400003022da20000c0ab5a99b9aa12a1c66e6a850ea99b9aa1756a66e6a85c8b00008c9
noncomputable def c562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24427628697) c562tll c562tlr
noncomputable def c562trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ea80cd4667550001b4dab540006d362a1c033519805419b972e000adcad039c8d000091aaa3400024690e40006d36
noncomputable def c562trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad50004adad0e40012b6b7550004adadc8b00066c7ad6a03351980028006b23016c0019b1ea8b00066c7
noncomputable def c562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2017159074918) c562trl c562trr
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19b9019adcac0030000), (unpackWindows 13 3 5 0x5516722c02dab5abab543aa543ab543aa8439002a00028000), c562t⟩
theorem c562tll_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tll.values = true := by
  decide +kernel
theorem c562tlr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tlr.values = true := by
  decide +kernel
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24427628697) c562tll c562tlr (by decide +kernel) c562tll_closed c562tlr_closed
theorem c562trl_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trl.values = true := by
  decide +kernel
theorem c562trr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562trr.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 2) c562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2017159074918) c562trl c562trr (by decide +kernel) c562trl_closed c562trr_closed
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 2) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 20619181217
noncomputable def c563tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4cf000c00f0c3c3cf0
noncomputable def c563tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8ffdfff43fdcfc4ff1ffc73fd
noncomputable def c563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c563tll c563tlr
noncomputable def c563trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef338c0e300800ec0380ce
noncomputable def c563trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc0300ff0033f3bfce000cc03
noncomputable def c563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c563trl c563trr
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tll_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tll.values = true := by
  decide +kernel
theorem c563tlr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tlr.values = true := by
  decide +kernel
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c563tll c563tlr (by decide +kernel) c563tll_closed c563tlr_closed
theorem c563trl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563trl.values = true := by
  decide +kernel
theorem c563trr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563trr.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c563trl c563trr (by decide +kernel) c563trl_closed c563trr_closed
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 20619189217
noncomputable def c564tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x43f6d9990000000ca0400019fb6950170000266617500cfde00000000060000280cfde09c14033f782f7500cfde0
noncomputable def c564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f6d30201540000c08b89800030256260000c0a0ac00009d19c2e67eeea617b99fbba9bdee67eeea6eac00009d1
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1183290735529) c564tll c564tlr
noncomputable def c564trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x217b80cf56ebdd4001b8f913800cf56e9c2e033d5ba7050006e3e82b8000286aeae0000a1a022667ee0da1750006e3e
noncomputable def c564trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd400531ce7050014c7385d400531ce0ac00067cf0001b69900c0028006c2b01700019f3eeac00067cf
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968034670) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x19fb019efdb40030000), (unpackWindows 14 3 5 0x2eac415801717bde17bce17022689c2f7542ea9c1400200028000), c564t⟩
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tll.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlr.values = true := by
  decide +kernel
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1183290735529) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trl.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trr.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968034670) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 20619197217
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3300ff30020c0383003003c403fd000c030f0300c4c002
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 21899045217
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f300cc0ef03bc03c008cf1f3c40f100c3031c3c4c02
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 24459053217
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330c03f030cc0e300f0c3c00800dc0340f100c3031c3c4c02
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 24459093217
noncomputable def c568tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd333c4c0f1033c4c00d300c43330cccc33030000c0303000cc000f1
noncomputable def c568tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f0c30f30c30cc0c3003cc00f33030cc38300ecc038c0c23000b30023330b330e
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c568t⟩
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  decide +kernel
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  decide +kernel
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 24459173217
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b00008992a1c6ee6a8400000032810001958ca040001bb9595439003773a1d5400ddce800000000600000772b180000a03773a2b5400ddce8
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x45a20000c0aa8b00008c901500000c08b6880003027234001bad6a8d0006eb5756a6ee6a86b5a9bb9aa10174001bad5c8b00008c9
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1162488814241) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d540006776ad500019dd9d5a80dd466ad6a03751990e4000677601506ee5cb8a8700dd466000bdcad039c87000091aaa1c00024690ea80dd466
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xad50033756c00280cdd5b4390033756dd5400cdd5b016c0019b1dc8b00066c74390004acedd540012b3bad50004aceea8b00066c7
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671116067) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xdd3773dcac0030000), (unpackWindows 13 3 5 0x5516722c02dab5abab543aa543ab543aa8439002a00028000), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1162488814241) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671116067) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 395045237
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0303c40300033002
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1675045257
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 2955045257
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 4235045257
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc02303800303c400200c000c00c7002
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 5515045257
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc0303c700200c000c00c4c02
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 8075045257
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 9355045257
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 10635045257
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc02303800303c400200c000c00c7002
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 11915045257
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc0303c700200c000c00c4c02
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 15755045257
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c703130c7c313033c0c00c000cc030031
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3f3038c03c008c02f00bc03
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 17035045257
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 18315045257
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 22155045257
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 23435045257
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf02c008c02cc0833100c000c00c40f1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f0c0cf0300fcf0ec308cc23038c03
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 24715045257
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330203c7002300803100c03300030331
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0c0c300fcf0ec308cc23038c03
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 395045277
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc0e000c00200c000c03c7002
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 395045297
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03303800303c40300033002
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 395045337
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0303c40300033002
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1675045357
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 2955045357
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 4235045357
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc02303800303c400200c000c00c7002
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 5515045357
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc0303c700200c000c00c4c02
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 8075045357
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 9355045357
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c000c00c7002
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 10635045357
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc02303800303c400200c000c00c7002
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 11915045357
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc0303c700200c000c00c4c02
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 15755045357
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000bf031003c43031000c0000c000c4f031
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0fc303f3c0fc30033c00bf0020c038003f
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 17035045357
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 18315045357
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 22155045357
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3008c0e300c0f100c000c00c7002
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 23435045357
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3033c0cf0ec308c0e300cf02300b30203c40300030031c0080c2
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 24715045357
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf03030cf0ec308c0e300f302c008c0200c40300cc000c03c4f02
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 395045377
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc0e000c00200c000c03c7002
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 395045397
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc03303800303c40300033002
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 395109437
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf03000cc03303b302c308f0ec0080f10334f3000c0c3000f0302
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 395117437
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf033c3b0c23038c03c0080f10334f3000c0c3000f3302
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 395189437
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0cc030c0cc0e0f0b3c23c3b30203f700200f003030c0f3003c70c2
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 395197437
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc033c0cc0ec30b3c23c3b00203c40fd3cc003030c033000f3302
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 1675045457
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4c3c00c303000f3c3c
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303fc0ec00bc023038c03
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 2955045457
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00fc03cc0e300bc02300f0f130c40f100c403000f303cc0c7002
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 4235045457
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c0e300c0f100c003c30c7002
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 8075045457
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff008c0e300c0f100c003c30c7002
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 10635045457
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc0f0038c0e000c002c008c3100c003c03c7c02
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 11915045457
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf303cc0e000cc0303c700200c003c30c7c02
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 15755045457
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f300fc02303bc0303c4c31f0c4c3c00c003cf0f3002
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 17035045457
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff008c0e300c0f100c003c30c7002
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 18315045457
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f300fc02303bc0303c4c31f0c4c3c00c003cf0f3002
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 23435045457
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0330fc0ce0038c0e000c002c008c3100c003c03c7c02
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 24715045457
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02c30b002f00b30230c4f3100c033000f00f1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f3c38c03cf0bfc23038f03
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1675045477
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e300f00200c003c03c4c02
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 2955045477
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c003c00c7002
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 4235045477
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc03000b00200c003c03c4c02
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 5515045477
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038003300f00200c003c03c4c02
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 8075045477
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e300f00200c003c03c4c02
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 9355045477
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c0f100c003c00c7002
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 10635045477
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc03000b00200c003c03c4c02
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 11915045477
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038003300f00200c003c03c4c02
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 15755045477
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fc03f30fcc03f008c0ef00f002f0c40f1f0f003000f0c3c30c4c02
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 17035045477
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300f00200c003c03c4c02
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 18315045477
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300f00200c003c03c4c02
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 22155045477
noncomputable def c630t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300f00200c003c03c4c02
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  decide +kernel
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 23435045477
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0c0cf033c3b0c23038c033c08c02cc080f100c003cc0080c2
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 24715045477
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0c0c33c3b0c23038c03cc0b002300803c00c033003c4f02
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 395045497
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0303c403000f3002
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 395109537
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330080302c0008c002c300800f100fc400f0000c03030000f000cd
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc030f00cc0030c00c0c03330383c0e30c08c00e0c03830ce
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 2) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 2) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 395117537
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3008cc0200337000230008003c003c40c30000c03030003c003f1
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0300c0cc0030c00ccc03330383c0e30c08c00e0c03830ce
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197378) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197378) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 395189537
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3008cc02003f7000230008003c003c40c30000c03030003c003f1
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c0f033000c30033300ccc0e0f038c00e33c0803c20c03830ce
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 395197537
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3008cc02c000803f1003f4c002003c4003c030f00f30000c03030003c00cf1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c03c33300cc0030c00c3c030fc38cc0e0f038c00e33c08c3c20c03830ce
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 395045557
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0303c403000f3002
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 395045577
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cf033038f0e300f30203080f100c003cc00b0c2
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 395045597
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0c0c33038f0e300f002cc0803c00c033003c70c2
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 459053217
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c03003403003c7002
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 8139061217
noncomputable def c642t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c00d00c003103c7002
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  decide +kernel
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 8139069217
noncomputable def c643t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc023038003003400200c003103c7002
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  decide +kernel
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 8139077217
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc03003700200c003103c4c02
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 459093217
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c03003403003c7002
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 8139101217
noncomputable def c646t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3008c0e300c00d00c003103c7002
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  decide +kernel
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 8139109217
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03003cc023038003003400200c003103c7002
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 8139117217
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0e000cc03003700200c003103c4c02
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 459133237
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf40f133c7cf1f0c0c0c00c303030c3c0c
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03303bc0e300fcfdf0f40fd33f7002
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 459133277
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230380f100c0c30303003d
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 459133337
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c0fdc008c0e30300f100c0c30003003d
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 459133357
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230380f100c0c30303003d
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 459133437
noncomputable def c653t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc0e300fcfd03f4cfdc008c3d03c403d30f003030c3c30f0f3c3d
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  decide +kernel
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 459133497
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc0e300fcfd03f4cfdc008c3d03c403d30f003030c3c30f0f3c3d
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 459133557
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0303f700230380f100c0c3030f003d
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 8139149217
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e300f00200c00f100f4c02
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 459157217
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0300f403003c7002
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 3019173217
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18c88000302000a000103805600d88e163180002324ac600068c901500000c0800000d6595631800022640000003281000000006000001acb1800001658ca040029b16aa1
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5600d2647000a6c6195cac600126472b18001991d8c600066476318004991cac88006962000a001ac8ca870006c5a6322000246805400d672e016a036316805400d8b3b
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 699184142) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd801ac6b2c0030000), (unpackWindows 6 3 5 0x18c6158c015802a00028000), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 699184142) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 4299173217
noncomputable def c659t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3000c30030c038f0023003830cec000803f1000f43031000c000f0003c4c002
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c659t⟩
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  decide +kernel
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 5579173217
noncomputable def c660t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3000c30030c038f0023003830cec000803f1000f43031000c000f0003c4c002
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c660t⟩
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  decide +kernel
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 9419173217
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f3000c30030c038f0023003830cec000803f1000f43031000c000f0003c4c002
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 10699173217
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30008003d0000b00020c0c400f1000c000f0000c403f1
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cc0030c00c000f0c03830ce3c008000e300380003
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 11979173217
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00200fc4003dc00083031000c000f0000c400f1
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3000c30030003c30ce3c008c00e0c0380003
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 2) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 2) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 15819173217
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000803f1000f700023c0c7f031000c000f00c0c400f1
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f0c00c303f3c0fc30cefc008c00e0c038c003
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61442) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61442) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 17099173217
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303f3000c30030c038f0023003830cec000803f1000f43031000c000f0003c4c002
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 23499173217
noncomputable def c666tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000803f1000f400020c0c40c31000c000f0000c400f1
noncomputable def c666tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303020f008fc0200c0b0c020c008f00203008cc02
noncomputable def c666tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c666tll c666tlr
noncomputable def c666trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc338cc0e0f03800ce30038300e0cc0800c2000380c0e
noncomputable def c666trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f00c0c003f0c0fccc033000c30030300c3c03
noncomputable def c666tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c666trl c666trr
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c666t⟩
theorem c666tll_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tll.values = true := by
  decide +kernel
theorem c666tlr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tlr.values = true := by
  decide +kernel
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c666tll c666tlr (by decide +kernel) c666tll_closed c666tlr_closed
theorem c666trl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666trl.values = true := by
  decide +kernel
theorem c666trr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666trr.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c666trl c666trr (by decide +kernel) c666trl_closed c666trr_closed
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 24779173217
noncomputable def c667tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30008f00200fc4003dc0008033103cc43031000c000f00f0c400f1
noncomputable def c667tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2c3308cf023fc0b00c230c08f30233008fc02c0c0b0f02
noncomputable def c667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c667tll c667tlr
noncomputable def c667trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cce3000cc30e33c3830ce0c038cc0ec0f0833c2300383c0e
noncomputable def c667trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f003fc303f0f0fc033f33c0c0cc33300c3c0330c0c03c3
noncomputable def c667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c667trl c667trr
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c667t⟩
theorem c667tll_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tll.values = true := by
  decide +kernel
theorem c667tlr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tlr.values = true := by
  decide +kernel
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c667tll c667tlr (by decide +kernel) c667tll_closed c667tlr_closed
theorem c667trl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trl.values = true := by
  decide +kernel
theorem c667trr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trr.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c667trl c667trr (by decide +kernel) c667trl_closed c667trr_closed
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 459181217
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c0300f403003c7002
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 8139189217
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3033c0cf0ec308c0e300cf02300b30200f403000c40f1c0080c2
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 8139197217
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c30f300cc0e3c38f03c30b002cc080f100c033100f4cc2
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 14539197217
noncomputable def c671t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030c3c33038cc23f08c030ff40f100f4ff000c0cf00cc7002
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  decide +kernel
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 523045217
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300cc0e000f00200c00f1000800e
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 8267045217
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300c00fc00803003c4c0e
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 9547045217
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e300f00200c003103c4c02
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 14667093217
noncomputable def c675t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0c03f3c3b0c23038c03c0080f1033433000c0c303cc3302
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  decide +kernel
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 14667173217
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x43100742908002c27740e43100001c68002800040e0001084eeb40540000302000a69dd0380004ee32810017484270000000032810016001a7000000000180000069dc60000042771800016e84270000000d3bad
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5442908332a19485208c05401d0833000b484208ca86000e823000ae84208ca863a148230001084165c054421365e0000034165ca86521044e2a180019138a863a1044e0150034d9780028006823
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152194775618) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x427734ef4851d0a421301a70a429083a1003a000380030000), (unpackWindows 4 3 5 0x2a1802a00028000), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 2) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152194775618) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 14667197217
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30b002cc080f100c0c303cc00fd
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf030f0cc033038f0e000c303
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 21067045217
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c003f0c03830ce3000f00023000800f1000c000f000fc4c00e
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 2) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 22347045217
noncomputable def c679t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300c03fc00803003c4c0e
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  decide +kernel
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 8395061217
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xdc0370f133c7cf1f0c003100c303030c00f1
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03fc0e30cfc33c008c02c334ccdf334c0e
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 21195061217
noncomputable def c681tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133c3cf000c40f000c0c30f0c30f0
noncomputable def c681tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33700d0337ff10fc73f13fc400d
noncomputable def c681tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c681tll c681tlr
noncomputable def c681trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e000b0023008fcdf3343cdcf37fcd
noncomputable def c681trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffc3300ff033333bcce00ccc33
noncomputable def c681tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c681trl c681trr
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c681t⟩
theorem c681tll_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tll.values = true := by
  decide +kernel
theorem c681tlr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tlr.values = true := by
  decide +kernel
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c681tll c681tlr (by decide +kernel) c681tll_closed c681tlr_closed
theorem c681trl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trl.values = true := by
  decide +kernel
theorem c681trr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681trr.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c681trl c681trr (by decide +kernel) c681trl_closed c681trr_closed
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 715093257
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf00230380f100c3c300c30ccd
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 715093377
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc333cccc0e3c38033cc0b0c23f34002c00b3c2
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 715093397
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccf0e00ccc33c30b3c23f37002cc08c0e
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 715093457
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f038c33c008ccdf334c0e33c7f3c03c433c00c3c303cf3cf1
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 715093497
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3303bccdc008c3303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 715093577
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf13334ff0ffc033cfcc0cf000c3c300cc3cf0
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333cccc0e3c38c33030b0c23f37002cc0b3c2
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 8395101217
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0e30ccf33c30b3c2300b3023c08c0e
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 18635101217
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0e30ccf33c30b3c2300b3023c08c0e
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 715109217
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0337ff003c4ccdf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333ccc0330c38f0e30cc3c2cf080c20c0b302c308c0e
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 8395117217
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340f13337cf000c3c30fcc3ff0
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc333cccc0ecc0b0c2cf08f0e
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 21195117217
noncomputable def c692tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc33cf03f3c333f0cc3c0f0f0000c330303c0c00cf0
noncomputable def c692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcd30f3433cd33f34c0cd3ffc000f100fc430cd
noncomputable def c692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c692tll c692tlr
noncomputable def c692trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0e30038300e30c3b03c23000b00c2c330b0fc2
noncomputable def c692trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f33ccc3f3300cfcc3330f338c0330c0cc3333
noncomputable def c692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c692trl c692trr
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c692t⟩
theorem c692tll_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tll.values = true := by
  decide +kernel
theorem c692tlr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tlr.values = true := by
  decide +kernel
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c692tll c692tlr (by decide +kernel) c692tll_closed c692tlr_closed
theorem c692trl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trl.values = true := by
  decide +kernel
theorem c692trr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trr.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c692trl c692trr (by decide +kernel) c692trl_closed c692trr_closed
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 715173377
noncomputable def c693tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x541409eeb00b75027bac05432e9ee6c150cee7b9b0015409eeb0150c800099800133dba660000027b714000000006000003a7b1800172000266150c827b9b0
noncomputable def c693tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa13dd6ea60a84f75ba900013d8ca040006dd3da5000b3dd6ea61756e7bac0bdd5b9eeb015056e7bac0bdd409eeb000556e7bac02dd5b9eeb000000003281
noncomputable def c693tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2299152284352) c693tlll c693tllr
noncomputable def c693tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a13dcf796ea84f73de582a0004f796ea80013de52aa13dcf796f7bcf75ba9000a004f794b7bcf75ba9016f3dd6ea550bcf75ba985ef3dd6ea4aa80013de5
noncomputable def c693tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa8000054e82a00001539505027b63a5414e9ed8e95056e7b63a000a09ed438002ba7b50e54140000c080004f6e302000a0001438002ee7b50e
noncomputable def c693tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c693tlrl c693tlrr
noncomputable def c693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206276406185) c693tll c693tlr
noncomputable def c693trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a1b9ed53aea86e7b54e82a0e9ed53aea83a7b54e2aa1b9ed53a0a8027b54ebaa009ed53aea84f6e54e2aa13db953a0a84f6e54e2aa009ed538aa83a7b54e
noncomputable def c693trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x542fb9ed558b7bee7b55685eee9ed55af7bba7b556016fb9ed55805bba7b556542ee9ed55a17b827b556542e09ed558b7b827b556bdee09ed558b7bba7b556
noncomputable def c693trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24564446550) c693trll c693trlr
noncomputable def c693trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdd5b74e1b80554f7386e5415b74e1b8b756dd386e85d5b74e1ba175001386ebdd4004e1b9505001386ebdefb9ed558055001386e2dd4004e1b80556dd386e
noncomputable def c693trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20a84f6ccabbaa13db32ae0a80006cabbaa0001b2acaa84f6ccab0001b71920c0028006cab2dd53dce1ba1754f7386ebdd53dce1b8aa80006cab
noncomputable def c693trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444534499438) c693trrl c693trrr
noncomputable def c693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2301010359638) c693trl c693trr
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206193087822) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdcf6e9ec13dcf73dba6004e7b70000), (unpackWindows 15 3 5 0x17bde17b96f7542e02deea841502aa17baa17516ea541402a80028000), c693t⟩
theorem c693tlll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlll.values = true := by
  decide +kernel
theorem c693tllr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tllr.values = true := by
  decide +kernel
theorem c693tll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2299152284352) c693tlll c693tllr (by decide +kernel) c693tlll_closed c693tllr_closed
theorem c693tlrl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlrl.values = true := by
  decide +kernel
theorem c693tlrr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlrr.values = true := by
  decide +kernel
theorem c693tlr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c693tlrl c693tlrr (by decide +kernel) c693tlrl_closed c693tlrr_closed
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206276406185) c693tll c693tlr (by decide +kernel) c693tll_closed c693tlr_closed
theorem c693trll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trll.values = true := by
  decide +kernel
theorem c693trlr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trlr.values = true := by
  decide +kernel
theorem c693trl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24564446550) c693trll c693trlr (by decide +kernel) c693trll_closed c693trlr_closed
theorem c693trrl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trrl.values = true := by
  decide +kernel
theorem c693trrr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trrr.values = true := by
  decide +kernel
theorem c693trr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444534499438) c693trrl c693trrr (by decide +kernel) c693trrl_closed c693trrr_closed
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2301010359638) c693trl c693trr (by decide +kernel) c693trl_closed c693trr_closed
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206193087822) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 715173397
noncomputable def c694tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdd409eeb000000003281541409eeb00b75027bac085d409eeb0150c8000998001209edae0000027b714000000006000006dbb18001720002660055027bac0
noncomputable def c694tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f7bcf75ba9000a004f79550bcf75ba92def3dd6ea617bcf75ba982a13dd6ea6ea84f75ba900013db7694002cf75ba92aa13dd6ea405bcf75ba9
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58077825) c694tll c694tlr
noncomputable def c694trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x542e09ed558b7b827b55682a0000153aea8000054e016e09ed558002800050e000bb6ed438055000030282a0004f796ea80013de554140000c08aa8027b536
noncomputable def c694trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20a80006cabbaa0001b2ac0004f6e483000a001b2acaa80006cab2dd4004e1ba175001386ebdee09ed5580554f6d86e5414004e1baf75001386e
noncomputable def c694tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2300897113430) c694trl c694trr
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732292005349) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x27bdb76004e7b68000), (unpackWindows 15 3 5 0x17bde17b96f7542e02deea841502aa17baa17516ea541402a80028000), c694t⟩
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tll.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tlr.values = true := by
  decide +kernel
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58077825) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694trl_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trl.values = true := by
  decide +kernel
theorem c694trr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694trr.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 2) c694tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2300897113430) c694trl c694trr (by decide +kernel) c694trl_closed c694trr_closed
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732292005349) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 715173577
noncomputable def c695tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15409eeb0190c800099800133dbe66005c8000998000000006000003e7b180000009ede5150c8000998
noncomputable def c695tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f3dd6ea40006df3da5000b3dd6ea4000000328155d409eeb02f75027bac0829809eeb000004f63281
noncomputable def c695tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787323796160) c695tlll c695tllr
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaf9ed438002800050e000a09ed439905000030201540000c09505000030200013dbcc0aea80013de5000a004f794aa80013de554153dd6ec4b7bcf75ba955ef3dd6ea6f7bcf75ba964153dd6ec54c80013de5
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245143255977) c695tll c695tlr
noncomputable def c695trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaa13dbd5394c8000054e2aa13dbd538aa8000054e641409ed8f95053e7b63e6414f9ed8faea8000054e
noncomputable def c695trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2deef9ed55805bbe7b55682aef9ed55957b827b556016e09ed55a0ab827b5562dee09ed55af7b827b556
noncomputable def c695trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428159919438) c695trll c695trlr
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5320001b2acaa80006cabbaa0001b2ac0006de6483bdd5b7ce1ba0a66df386e000a001b2acb756df386e8298004e1b80556df386e55d4004e1baf7bbe7b5560154004e1b8b75001386ebdd4004e1b95756df386e
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476326307158) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444453791294) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1f3d827bdbe6004e7b78000), (unpackWindows 17 3 5 0x5ef755ee5bde0ab80b753217540aa8414cbdd4aba8b75320a541402a80028000), c695t⟩
theorem c695tlll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tlll.values = true := by
  decide +kernel
theorem c695tllr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tllr.values = true := by
  decide +kernel
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787323796160) c695tlll c695tllr (by decide +kernel) c695tlll_closed c695tllr_closed
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245143255977) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trll_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trll.values = true := by
  decide +kernel
theorem c695trlr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trlr.values = true := by
  decide +kernel
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428159919438) c695trll c695trlr (by decide +kernel) c695trll_closed c695trlr_closed
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476326307158) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444453791294) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 715189217
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c40fd33f4cf000c0c30f0c0ff0
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f3803330ccc0ec0083c200380ce
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 8395197217
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdffc00f133f7f3000c3c300cc3cf0
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cc333cccc0ecc0b0c2cf08f0e
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 9675197217
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc008c0203c4cfd3ff7ff000c7f3000c3c30f3c0331
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c3cf30ccf33003cfc23038cc23c0b0c2cf08f0e
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 16075197217
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0e30cccfd00c3c3003c7002
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 18635197217
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff303bcfdc0080f100c3c3033f4c33
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 8459045237
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c4c0c00c30300033c0c
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303fc0ec00bc023038c33
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 8459045277
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc33303c033f008c0e30cc002f0c40f1f0300300030c0c30c7002
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 8459045297
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4c0c00c000cc033c0c
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303f033f008c0e00ccc33
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 8459045337
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03cc33f008c0ef0cfc3103c4c0c00c000cf033002
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 8459045377
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002f0c40f1000bc0c00c000c3030c31
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc33303c0330038c0ef038c33
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 8459045397
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc333038033f0cf002f0c40f1f0300300030c0c30c7c02
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 8459045457
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f30cfc02303bc3303c4c31f0c4c3c00c003cf0f3002
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 8459045477
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f30cfc02303bc33c00bc3103c4c3c00c003cf0f0c02
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
