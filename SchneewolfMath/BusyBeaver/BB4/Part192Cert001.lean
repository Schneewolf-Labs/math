import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c127M : Machine 4 := unpackMachine4 15617535597
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03d003c4303d3c0f4f03c000c0f030fc0c3f03c
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ff003fc30ff3c3fc0f033c3f7f0fd00f0803c3
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 2) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 2) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 15617559217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000fc3c20000f00030c0f403c2000c000f1c03c703c2
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ffc0f0fc3c3003fcff0303c0f0f03f3c0c03c3
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 2) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 2) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 15617575237
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f080f0300f0c00f1000c0000c00330303d
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 2) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 15617575257
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303d003f40ff1003c403f1000f400cc00f3003f0000c000f003fc00fcc
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00f0c0fc3003fc03c203f080ffd00ff433fd0fff40f03
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 15617575337
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff033fc0f030ccf403c200f0c00f1033c400cc000c0033003330303d
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 1 3 2 0x0), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 15617575437
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fc00ff000fc0c3f0f0fc0c0f0f03c000c0f030fc0c3f03c
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3003fff0fd00f080f030c0f430fd3cff3f3fc003c4f0fd
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 2) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 2) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 15617575457
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c303d000c000fc003c403c2
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 2) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 15617575537
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400f103fc4303d003f003fc000c003f003fc00ffc
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03f0c00ff00ffc0f030fff403c203f0803c3
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 15617575557
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd00fc40ff10c0f40ffc000c000fc00ff000f1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03f0c00ff00ffc0f030fff403c203f0803c3
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 15617575577
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c303d000c000fc003c403c2
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 15617575597
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc0f0300f0c303d000c000fc003c403c2
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 15617583217
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd003f430fd00ff40ff1000c000f100fc4303d
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03f0c00ff00ffc0f030fff403c203f0803c3
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 15617599217
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0xff03c0c03c30c0f40030003c403c2
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 16900647337
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x112e0dad75c9454d6b5ae112e000375c44b801b5d72515006d6b80000000060251500001809454000dae25150dad6b8
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x44a2d6b6ea5128806dba944a236b6ea40000003281022401babc00890daeaf00224d6babc11288003ba9
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1180635420508) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x44a201b95580890db7e460224d6df9180003ab9d220010d757324000006530244a200014380890077e46
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10eae65ac0890dd58e70224d75639c089000389744a2d6b95580000ca640300015ce900c004006591b
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1179117086038) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088249033) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7572d7546eab5ae1b5c01b9ad68dad00da01940018000), (unpackWindows 4 3 5 0x22489440040000), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1180635420508) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1179117086038) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088249033) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 16903847217
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc0f0300f0c033f0c30803c2000c0c031003c4300e
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 16932663217
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3c20c0f803c20c008c0c2c0f0b00f1300370031000c0f030003c430cd
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff30f0c003fc00fcc0c300f0ccf0303c0f0f030fc0f03c3
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13059) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13059) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 16932671217
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c230f0830cdc0334c0cd00f0800f1c03c73030000c030303c0c000cd
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff00f0f03c330f0f0f0333c0c303ec00f8c03e03c0c3f03
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 16932679217
noncomputable def c144t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f003fc303e03c0c03c30c3373002000c0f030003c403c2
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c144t⟩
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  decide +kernel
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 16932703217
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x44ba01d20e80000065302449a00016380005357c22449a000e8b40890074d35000000006024d580001800000000ca040040e9abc9
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x890e90ef702243a3badc0890e9a6df00114d5e58c0890003697449a01d1da80000ca64030001abe100c004006591b
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1180713830466) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x74d535700e801940018000), (unpackWindows 4 3 5 0x22489340040000), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1180713830466) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 16932711217
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c00ff0300c303e00cf80f0303c0830cd00f3430f0000c0f030003c403c2
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 16932719217
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f003fc303e03c0c03c30c33430c2000c0f030003c403c2
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 16932751217
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c00fffc0f8303e3c0f80f03fc3f430fd3c3f7f030000c0f030003c403c2
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 16932759217
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03f003fc303e03c0c03c30c3f7f002000c0f030003c403c2
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 743855277
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30030f3f000033000ccc0c033f0000c0c0300c0c333f0
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd0c03400cdc033700f1c0f30c3cc003c430f1
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 972) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f803c2c0f08c3c20ff34000203f370fcd33f370002
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3303ccf0f3333ccf003300ffb03fe000ccc033
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196862) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 972) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196862) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1985455297
noncomputable def c151t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0330f343c20ccc0f103303cc3fc003030c0cf000300cd
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c151t⟩
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  decide +kernel
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 3265455297
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103303cc00c4ff000c0c3033c000c
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3c203343cd0308033
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 8385455297
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c3c20ccc30f03c40cc0f30cf000c03303fc03cd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 9665455297
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c30f033c33303083c2003c0f100c4331033003033c0ff00f303cd
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 10945455297
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330cc033ff00030c0cf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cdcf370cdc3c40cd33373cc3f30ccc03330cc0f300f1
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc330ccc033cf08fc2c0cf3023c08c02000b0020c083c2
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3f3003f0f33ccc0f30fcf00f
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 1) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 21185455297
noncomputable def c156t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f083f10f343330f30ff00330cf000c00f00fc00f1
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c156t⟩
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  decide +kernel
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 22465455297
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3330f343c200fc3cc03c4ff000c0cf003303f1
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 23745455297
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc33303083c200fc3cc03c4ff000c0cf003303cd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 708655457
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc33700f10c337303130ff03031003c403fcc00f0c03c3cfc000300cfc333f0000f303fc
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3333ccc3f3303ccf00ce3033b0f3330f0803c2c0f083fcdc3f34cfcdcff3400ce
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 711855457
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33730cdc03c73031003c7000dc0ff0c03c00ff333f0000c033f03cfc0c3fc
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf0f33303380f3333ccc03c2c0f083fcdc3f34cfcdcff34c3c2
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 715055457
noncomputable def c161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fc000f0c03c00ff333f0000c030300cfc0f3f0
noncomputable def c161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcdc033430cdcc33700f10c0c73031003c400cd
noncomputable def c161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c161tll c161tlr
noncomputable def c161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000ec0f08c3c200038000233f343fcdcff3403c2
noncomputable def c161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33c3ccccf330fccf0033c0338c0ce000cc0f33
noncomputable def c161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c161trl c161trr
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c161t⟩
theorem c161tll_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tll.values = true := by
  decide +kernel
theorem c161tlr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tlr.values = true := by
  decide +kernel
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c161tll c161tlr (by decide +kernel) c161tll_closed c161tlr_closed
theorem c161trl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trl.values = true := by
  decide +kernel
theorem c161trr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161trr.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c161trl c161trr (by decide +kernel) c161trl_closed c161trr_closed
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 724655457
noncomputable def c162tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6985cb97301a580ae9c006979cba7001a600ae5cc0012e9d6e6000d172e9b0000000006034b8000058c00120196e6000d672e9b0
noncomputable def c162tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4eb7d250000000ca041a58003815000032df49400d3a755dc06999cb97334b8672e5cc003401957717058000281
noncomputable def c162tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3622829221324) c162tll c162tlr
noncomputable def c162trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1974eba74c5e739cb95c179ce72e41a5e5d38555c1602e72e74c59739cb90035974d8b74c58005cb9d31602e72e57059739cb9
noncomputable def c162trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ea648306999ce5cbb4b8673972e0000329920c1a6173972e0000e9d4c0b4b8000572e069802e5cbb4b8173972e
noncomputable def c162tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c162trl c162trr
noncomputable def c162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3512546861) c162tl c162tr
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xce725ce405cba75cba79cb8b9700ae00ca00140018000), (unpackWindows 5 3 5 0x1ad2e00d301a58000), c162t⟩
theorem c162tll_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tll.values = true := by
  decide +kernel
theorem c162tlr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tlr.values = true := by
  decide +kernel
theorem c162tl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3622829221324) c162tll c162tlr (by decide +kernel) c162tll_closed c162tlr_closed
theorem c162trl_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trl.values = true := by
  decide +kernel
theorem c162trr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162trr.values = true := by
  decide +kernel
theorem c162tr_closed : every (GhostNGram.checkLocal c162M c162S 2) c162tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c162trl c162trr (by decide +kernel) c162trl_closed c162trr_closed
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3512546861) c162tl c162tr (by decide +kernel) c162tl_closed c162tr_closed
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 727855457
noncomputable def c163tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fc33cf000fc300f0cff00ffc0c33c30fc0ccf00f3c0c0f0000c0c0300c3c033f0
noncomputable def c163tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f1003c430f10fcc7333103cc73f3100cc4cffccc0c4c3fc333f003fc03ff03331
noncomputable def c163tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c163tll c163tlr
noncomputable def c163trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cd0f3373ccd0c3343f0dcfc3730cd0cc34300dcc0343ff10cfc733f1cffc7330d
noncomputable def c163trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3333f38033330f38ccce00f380fce303380cc200f083fcdccf340fcdcff340cce
noncomputable def c163tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c163trl c163trr
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c163t⟩
theorem c163tll_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tll.values = true := by
  decide +kernel
theorem c163tlr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tlr.values = true := by
  decide +kernel
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c163tll c163tlr (by decide +kernel) c163tll_closed c163tlr_closed
theorem c163trl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trl.values = true := by
  decide +kernel
theorem c163trr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163trr.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c163trl c163trr (by decide +kernel) c163trl_closed c163trr_closed
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 734255457
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cdcc3c7300d003c4c3fccc0c430f1303f0f3f0300f0f0f0000c0c0300cfc003fc
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f33cccccc3ce0cccc0f333033b3fcd00f080fcd0cf3733cd0ff3403ce
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 740655457
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c403fccc0c4f031cc0f0f03c000c033f0300f3f03c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33cc3f8f0fefc3f8c0fe0c3340fcd00f0830fe
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 743855457
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1cc0c400f10c3c4c03c000c0c0300cfc003fc
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc03fe30ff803c20c33730cd03f34c0fe
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 756655457
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe03ccc30cd03f3403c200ff33031000c033f0300f000f1
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 759855457
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff0c0fc00ff03ff0000c0c0300cfc0c03c
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc433f1ccfc430f133ff33031003c730f1
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3733cd03f3730cdcffc7300d0c33433cd
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc0ffe33ff803fe00f080fc2303f8c3fe
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 727855477
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc0ff03f000c00f033c0ff0
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccce3f383c2003430d0f34c0e
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 756655477
noncomputable def c170t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83330f08c3e33f83fc03c4ff000c0cf003f03cd
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c170t⟩
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 1) c170t.values = true := by
  decide +kernel
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 763055477
noncomputable def c171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff833333f8c3e03f83fe0f343fc03c4ff000c0cf003f03c2
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c171t⟩
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  decide +kernel
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1985455497
noncomputable def c172t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf330c33c03c2cc3340fcdcc0cc03fc003c433f0000c0f030300f030cd
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c172t⟩
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  decide +kernel
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 3265455497
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f3ff000f3cf000c3c3033c0ff0
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0370f10fc7031c3f03fccff00f1
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf08fcd33343cdcf34cc2
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3f30f333cc0f0ccf3333ccc30f
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 9665455497
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40fc0ff03f000c00f033c0ff0
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3c2003430d0f34333
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 1) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 1) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 708671477
noncomputable def c175t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ce03ccc0fcd00f08300e003f000f1000c0c0300cfc030f1
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c175t⟩
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  decide +kernel
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 3278271217
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d03343cd3fc003100c0c3033c00f1
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3ce0f0800e0338033
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 1) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 4558271217
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cd0f34ff000c0c3033c00f1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 5838271217
noncomputable def c178t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303383ce0ccc3c203343cd3fc003030c0cf003c400e
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c178t⟩
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  decide +kernel
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 8398271217
noncomputable def c179t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf003c3ce0ccc30f0f080f10f34cf000c03303fc00ce
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c179t⟩
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  decide +kernel
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 9678271217
noncomputable def c180t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c30f033c33303383ce003c0c203c43cd00c403033c0ff00cc43c2
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c180t⟩
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  decide +kernel
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 12238271217
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303383ce0ccc3c203343cd3fc003030c0cf003c400e
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 16078271217
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff030c4cf000c0c30f0c3cf0
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf340cd33c4ff130370cd
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce033b0ce0f3800e0f0b3c23f0b00e
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0cff33f03fcf3330cc333cccc03f
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 17358271217
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe0f0b3c23f08c020f373cd3f34cc2
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f38033c0cc3ce033b0ce333b3ce
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f3ccc03fc0ff33f
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 18638271217
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0bcfcd3ff340fcdc0334f0cdc3f3700f1fcfc000f10cfc000300c0c3f030ccfc000cd
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fc303f003ffcf3303ccf0f333fccf0033f0f38003300f3bc3c20003bc00ec0f38f033
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 2) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 21198271217
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f383c203383330fc4ff003c4cf000c00f00fc03cd
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 22478271217
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc33303383ce00fc3f10f34ff000c0cf003c43c2
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 23758271217
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc33303383ce00fc3cd0308ff000c0cf003c43c2
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 740671257
noncomputable def c188tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc330f3f00c33033f0000c03030cc0c333f0
noncomputable def c188tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f340fcdc3f3700cdc03c4c00d00334c0cd
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c188tll c188tlr
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfccccf330fccc0f3330ff8c033c3ccc03fe000fb003ec0f0b3fcdc000803c230f0b03fe
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c188t⟩
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tll.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlr.values = true := by
  decide +kernel
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 740671477
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f37c0cd3c33400cd003c700f1c033430fcccfc3f3f0fc0c000300c0c330300cfc330fc
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fccf0f33f3ccfc3fe00ffb03fe03ccfc03e000fb003ec0f0bcfcd3ff3403c2f0f08f03e
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 5867071217
noncomputable def c190tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcdfcfc000f1c03c433f0000c03030cc0c333f0
noncomputable def c190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf083002fc00bcfcdf03340fcdc3f34ffcd
noncomputable def c190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c190tll c190tlr
noncomputable def c190trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fecc3f803fec0ff8f03ef0f08003ec00f830fe
noncomputable def c190trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03c000fc003fcf33f00cc0f33c3cccff33
noncomputable def c190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c190trl c190trr
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c190t⟩
theorem c190tll_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tll.values = true := by
  decide +kernel
theorem c190tlr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tlr.values = true := by
  decide +kernel
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c190tll c190tlr (by decide +kernel) c190tll_closed c190tlr_closed
theorem c190trl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190trl.values = true := by
  decide +kernel
theorem c190trr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190trr.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c190trl c190trr (by decide +kernel) c190trl_closed c190trr_closed
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 18667071217
noncomputable def c191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00bf0023c337f0cd03f3400f10c337f030000c0f0300cfc330cd
noncomputable def c191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0fff03f03cccc03ff00fc03fecc0ccf03e300fbc03e0c3fbf033
noncomputable def c191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c191tl c191tr
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c191t⟩
theorem c191tl_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tl.values = true := by
  decide +kernel
theorem c191tr_closed : every (GhostNGram.checkLocal c191M c191S 2) c191tr.values = true := by
  decide +kernel
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c191tl c191tr (by decide +kernel) c191tl_closed c191tr_closed
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 3310271217
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff0c0c40f133c3cf000c0c30f0c0ff0
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2cf34fcd0008ccdc0340cdc3343cd
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f83fecffb03ecf08fc200f80fe
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3f30f333cf3330cc333ccccc0f
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 4590271217
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c2c0080c2cf34ccd0f34fcd03c4ff0ffc0cf000c3c30f3c30f1
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcfcc3cccf303f3333ccc30f30cc3fecff80fe3f0b03ec3f8333
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 5870271217
noncomputable def c194tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd3cfc000f1c03c433f0000c030303c0c333f0
noncomputable def c194tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf083fcdcff370fcd0c33730cd03f34cfcd
noncomputable def c194tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c194tll c194tlr
noncomputable def c194trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccc3fec00cc03fe30f08003e300fb03fe
noncomputable def c194trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc33cc00f0c33c3f3303ccf0f3333ccf3f33
noncomputable def c194tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c194trl c194trr
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c194t⟩
theorem c194tll_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tll.values = true := by
  decide +kernel
theorem c194tlr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tlr.values = true := by
  decide +kernel
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c194tll c194tlr (by decide +kernel) c194tll_closed c194tlr_closed
theorem c194trl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trl.values = true := by
  decide +kernel
theorem c194trr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194trr.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c194trl c194trr (by decide +kernel) c194trl_closed c194trr_closed
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 9710271217
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cd03f3430cd00c3400cdcc33433f0003c4f030000c030300c3c0000d
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0c33c03330c0cf303303ccc00fe00ff8003e0030803c2300f80033
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 16110271217
noncomputable def c196tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c4ff103c70f133c4ff0ffc0cf000c3c30f3c3c31
noncomputable def c196tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0bfc2c0083c2cf0b3cd3f37ccdf034ccd0f37fcd
noncomputable def c196tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c196tll c196tlr
noncomputable def c196trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccf333fff8c33f0cc3fecff8cfe03fb0fef3f8ffe
noncomputable def c196trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff0cff33ffcccc3ff0fcf3f
noncomputable def c196tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c196trl c196trr
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c196t⟩
theorem c196tll_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tll.values = true := by
  decide +kernel
theorem c196tlr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tlr.values = true := by
  decide +kernel
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c196tll c196tlr (by decide +kernel) c196tll_closed c196tlr_closed
theorem c196trl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trl.values = true := by
  decide +kernel
theorem c196trr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196trr.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c196trl c196trr (by decide +kernel) c196trl_closed c196trr_closed
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 17390271217
noncomputable def c197tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340f1c3c4ccdf3c0ff000c3c3033c3ff0
noncomputable def c197tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3c23f0bfc2330bcc23f37fcdf0083c2
noncomputable def c197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c197tll c197tlr
noncomputable def c197trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333cccc33f0cc3330ffb3fe03fb0fef3fbffe
noncomputable def c197trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfffccfcf3f30ffc3f0cfff3f
noncomputable def c197tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c197trl c197trr
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197tll_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tll.values = true := by
  decide +kernel
theorem c197tlr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tlr.values = true := by
  decide +kernel
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c197tll c197tlr (by decide +kernel) c197tll_closed c197tlr_closed
theorem c197trl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197trl.values = true := by
  decide +kernel
theorem c197trr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197trr.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c197trl c197trr (by decide +kernel) c197trl_closed c197trr_closed
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 18670271217
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd0c33730cd3c33433f0000c0f030fc0c000f1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fffc0cc0f333c0fc03fe00f08c03ef00fb3033
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 22510271217
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd0c33730cd00f3400f1000c0f0300cfc000cd
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffcc0cc0f330c0fc03fe000f8c03e003f83033
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 23790271217
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0ff833330fc3cd0f08ff000c0cf003c40fe
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 766271237
noncomputable def c201tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc3cf30c0ccf033033cc3cfc3f3f0000c033f0ccfc3000c
noncomputable def c201tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffcd00f083fcdcff34ffcdc3f34cfcd003c700f103f37cfcd
noncomputable def c201tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c201tll c201tlr
noncomputable def c201trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf330fccc0f33c3ccccf33c0ff8c3fe30f0bc3c200ffbc3fe
noncomputable def c201trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcc3ff3cffccfff3c3fcccff33fccfff3303fcfcff3
noncomputable def c201tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c201trl c201trr
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c201t⟩
theorem c201tll_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tll.values = true := by
  decide +kernel
theorem c201tlr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tlr.values = true := by
  decide +kernel
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c201tll c201tlr (by decide +kernel) c201tll_closed c201tlr_closed
theorem c201trl_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trl.values = true := by
  decide +kernel
theorem c201trr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201trr.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 2) c201tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c201trl c201trr (by decide +kernel) c201trl_closed c201trr_closed
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 2) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 1985479257
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103303cc00c4ff000c0c3033c000c
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3c203343cd0308033
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 1985479297
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0330f343c20ccc0f103303cc3fc003030c0cf000300cd
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 1985479457
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcdc3f34300d003c700f130334f3f0003f033f0000c33030ccfc300fc
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303cf30f3f000f33ccc3f3300f3cc03303ccf03c20ff3403c230f0b0f33
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 3265479217
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c03303083c20ccc0cd03c400d3fc003030c0cf000c43cd
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 4551879217
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d03343cd3fc003100c0c3033c00f1
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0ccc00f033c3ce0f0800e0338033
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 4558279217
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cd0f34ff000c0c3033c00f1
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c03300380ce0f38333
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 4583879217
noncomputable def c208tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c208tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23f3400203083cd03370cd33373cd
noncomputable def c208tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c208tll c208tlr
noncomputable def c208trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333300cf0330ccf0fe3f0803e03f83fe
noncomputable def c208trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c208tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c208trl c208trr
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c208t⟩
theorem c208tll_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tll.values = true := by
  decide +kernel
theorem c208tlr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tlr.values = true := by
  decide +kernel
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c208tll c208tlr (by decide +kernel) c208tll_closed c208tlr_closed
theorem c208trl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208trl.values = true := by
  decide +kernel
theorem c208trr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208trr.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c208trl c208trr (by decide +kernel) c208trl_closed c208trr_closed
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 4590279217
noncomputable def c209tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc337ff003c70f133c3cf000c0c30f0c0ff0
noncomputable def c209tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf83c2cf08fc2000b0020f373cd3f340c2
noncomputable def c209tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c209tll c209tlr
noncomputable def c209trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333cff803303fb0fe0ffb033
noncomputable def c209trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cfcc3c0cfc03cc0f0c3f0cf
noncomputable def c209tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c209trl c209trr
noncomputable def c209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c209tl c209tr
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209tll_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tll.values = true := by
  decide +kernel
theorem c209tlr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tlr.values = true := by
  decide +kernel
theorem c209tl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c209tll c209tlr (by decide +kernel) c209tll_closed c209tlr_closed
theorem c209trl_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trl.values = true := by
  decide +kernel
theorem c209trr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209trr.values = true := by
  decide +kernel
theorem c209tr_closed : every (GhostNGram.checkLocal c209M c209S 1) c209tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c209trl c209trr (by decide +kernel) c209trl_closed c209trr_closed
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c209tl c209tr (by decide +kernel) c209tl_closed c209tr_closed
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 5825479217
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c3330f08033003c0f10334cf000c0c303fc03cd
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 14785479237
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f00ffc33c203f3403c203ccc30cc003c433f0000c3003030030c0f1
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 14785479457
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcdc0337c0cd3c03400f1c03c400cd0c3f333f0fcfc33030000c030300cfc330fc
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ff00fff03ff000ffcf333fccf003f03ccfc3c2f00cc03c2f3f34ffcdc0f0b0f33
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fcc00), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 16071879217
noncomputable def c213tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c213tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd33343cdcf340cd3fc400d30370cd
noncomputable def c213tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c213tll c213tlr
noncomputable def c213trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cf38033c0cf0cecf08fc203383ce
noncomputable def c213trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f3ccc03fc0ff33f
noncomputable def c213tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c213trl c213trr
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213tll_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tll.values = true := by
  decide +kernel
theorem c213tlr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tlr.values = true := by
  decide +kernel
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c213tll c213tlr (by decide +kernel) c213tll_closed c213tlr_closed
theorem c213trl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trl.values = true := by
  decide +kernel
theorem c213trr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213trr.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c213trl c213trr (by decide +kernel) c213trl_closed c213trr_closed
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 16075079217
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c3103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2cf34fcd0008ccd30340cdc3343cd
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cf38033c0cf0ce3f0800e03383ce
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f3ccc03fc0ff33f
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 16078279217
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cd3fc4c0d0334ccd
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cf3b0330ccf0cecf08fc203383ce
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 16084679217
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x596000d85400b56ba7e05b160000a040000003281059602e9ec0165d6ba7b00000000060000480659980013a7c666000b16ba7e0
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16c596b5ae9b6160016ba56c580b5ae9b61602d6ba4165d74f6450000f8cec9400b174fc2d002d5d3f0b4000574f8d9
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13318949) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b15ad74bacb616b5d2e05b05ad74bacb656b5d2e0001a7c4c0acb60005d2e5b175ad6ba6d85d6b5ae900000194c0816c00b5d2e
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb69f15cfb2d95ae96fc16c56ba5bf002c019573ecb616ba5bf0000f89920ecb6000058f05b002e96fc16c16ba5bf
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13264003) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3128236399337) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad745ae805d56b52d6a02d74f8d74f00ca00140018000), (unpackWindows 5 3 5 0x2d8002d65b01658000), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13318949) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 2) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13264003) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 2) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3128236399337) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 16091079217
noncomputable def c217tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x596000d8556c580002810000000ca04004ceb88b8000000006000048065898001389e22e0004d6b88b8
noncomputable def c217tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194c08165ceb5ae105975ad6b841659713ae100013c46c940005711b2505b602e26e4165e275ae1
noncomputable def c217tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13310757) c217tll c217tlr
noncomputable def c217trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2c5c4f1b80004eb875a00015ae1d6816580b8732002d89d70b800b4eb5c2e002d5ad70b8000627875a
noncomputable def c217trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d5ae171c00b62785c7002d3ae171c00b170edaf00013c3920c000570e483b2d8000163c00b00655c7
noncomputable def c217tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 13264003) c217trl c217trr
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3072512252974) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad713ae313c00b8ad6b3ad713a971300ca00140018000), (unpackWindows 4 3 5 0x2d65b01658000), c217t⟩
theorem c217tll_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tll.values = true := by
  decide +kernel
theorem c217tlr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tlr.values = true := by
  decide +kernel
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13310757) c217tll c217tlr (by decide +kernel) c217tll_closed c217tlr_closed
theorem c217trl_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trl.values = true := by
  decide +kernel
theorem c217trr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217trr.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 2) c217tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 13264003) c217trl c217trr (by decide +kernel) c217trl_closed c217trr_closed
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 2) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3072512252974) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 16094279217
noncomputable def c218tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c218tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cd3fc4c0d0334ccd
noncomputable def c218tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c218tll c218tlr
noncomputable def c218trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cf3b0330ccf0cecf08fc203383ce
noncomputable def c218trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c218tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c218trl c218trr
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218tll_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tll.values = true := by
  decide +kernel
theorem c218tlr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tlr.values = true := by
  decide +kernel
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c218tll c218tlr (by decide +kernel) c218tll_closed c218tlr_closed
theorem c218trl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trl.values = true := by
  decide +kernel
theorem c218trr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218trr.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c218trl c218trr (by decide +kernel) c218trl_closed c218trr_closed
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 16103879217
noncomputable def c219tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c219tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cd3fc4c0d0334ccd
noncomputable def c219tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c219tll c219tlr
noncomputable def c219trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cffb0330ccf0fecf08fc203f83fe
noncomputable def c219trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c219tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c219trl c219trr
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219tll_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tll.values = true := by
  decide +kernel
theorem c219tlr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tlr.values = true := by
  decide +kernel
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c219tll c219tlr (by decide +kernel) c219tll_closed c219tlr_closed
theorem c219trl_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trl.values = true := by
  decide +kernel
theorem c219trr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219trr.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 1) c219tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c219trl c219trr (by decide +kernel) c219trl_closed c219trr_closed
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 16107079217
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf13fc70f1f0c40f133c4ff0ffc0cf000c0c30f3c0c31
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff083c2ff37c02cf083cdcf370cd30340cd3334fcd
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33333ccf0333ffbffe0ccfcfe0ffb0fef0f80fe33fb3fe
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fffcfc0ffc3fc33fccfcc3f00ff03ff0fcf3f
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 16110279217
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff133c40f1c3c7cf130c4ff0ffc0cf000c0c30f3c3c31
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc2ff083c23f37fcdcf0bccd0f370cdf0340cd33373cd
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3ccc333cccff33fffb3fe3ffbcfec3f8cfe0ffb033
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffff3f03ff33ff0fc33f3cff0ff
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 16116679217
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ff0ffc0c31f3c03f000c0c3033c33f0
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03370cd3334ff133c43f1cfc4c0d
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fecffb0333f080fe3f343c2cf0b0fe
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f3ccc03fc0ff33f
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 16119879217
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc334ccd0f34c0d0fc73f13fc40cd
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330ffb3fec0cc0fe0f0b3c23f0b0fe
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc33f3ccc03fc0ff33f
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 16123079217
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc0c3103c7cf000c0c3033c0ff0
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cd3fc4c0d0334ccd
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333cffb0330ccf0fecf08fc203f83fe
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 17351879217
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff0c0c7cf000c0c3033c0ff0
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3308fcd30083cdc0340cdc3373cd
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc0330cccccecf08fc23038fce
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 17358279217
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf08c02330b3cdc3343cd3f370f1ffc00f1f3c003030c0cf03fc00cd
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff33fc0fc33f03fcf330ccf3333f38fc23038ccec0cc03f
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
