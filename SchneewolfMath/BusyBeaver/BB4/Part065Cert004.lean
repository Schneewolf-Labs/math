import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c379M : Machine 4 := unpackMachine4 12294245207
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c4fc310c0c7cfc0000c4f031f3303cf00f0303cc0000003c000f0c03c3c0
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc8ff32ff0c83c323f0c8f3323c0c83cf10c0c8ff313ccc43f310c3c7f032
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c333cc38f00e3f038ff0e3ffc8f3f2fcfc8fcf23c3cbf0f2ff3cbfff2
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cffcf0cf3c3ccf3f33cf3cf0c33c3f0f0033c330f0303c030f03c3cf0cf
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 12297445207
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cf330ccf333fccfcf130cb031000003133c7c0e
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 12300653207
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9cb2dbdb2027200024b809cad96db2000a0001628004ef6ccd94e640000e0b357800058a0012cb33364004800bcb14e6a0009f0400000022810000000040335800001004e6a0002074004db6ccd9
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4ef7b6670012cb6d99c004db7b667027205b2d5d39a800b63f0272001eb2c004ad9666700016db2c9c000000b6170000cb32c9c00059964830273bdef6c8000016c4830001b65920c0006f6cb27
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42106076594) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x37bddb7b65b6b65b7b65b6c659805b00058000), (unpackWindows 4 3 5 0x2729cd40048000), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42106076594) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 12300733207
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3033c33330cbc0e33ccc3df0f40310003c0033c7032
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 12303845207
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4deecac90012c932b240049eecac900132bb2b24004800bab100000000402ae4800028100000008a0535880ecac9
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26b2bdeec809ab257bb2026a7bdeec809add92bb2000a000162809a800072eac6a001eec809a80f7bb2
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1963471143810) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4aec9270000002d85d35700ec9270000c93249c0005d924834d5c000120c000016c4830001264920eae48007617
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x137bdd95c0049ef765700132bdd95d35880f7657026a764a2ec09a9eec9470013764995c004b257657
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99535143) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41572858802) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f7bcaf73deec95c07bdd92bdd92bb0f76324c01d8002c0038000), (unpackWindows 6 3 5 0x9aa6b14d5d57240048000), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1963471143810) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99535143) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41572858802) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 12310245287
noncomputable def c384tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ef70cd9025a03c33640049f70cd900130dc336400000022810000000040000480127644baa0000a04004800bcc1
noncomputable def c384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9cef7bdc20273b86f70809c9f7bdc202730def7092dc8007dc2754a0000e08002800058a027200024b809c80fbdc2
noncomputable def c384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1323396313) c384tll c384tlr
noncomputable def c384trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6f70b274baa001e05c000000b81700010dc2c9c0006e1648302730dc376809cef70dda000005c120c00042d6483
noncomputable def c384trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ef7b8670013b86e19c0049f7b86700130dee19c09700f0b5700127dc2cdc0049e166bb025c0002b2c09680fb867
noncomputable def c384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115436327) c384trl c384trr
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42043117018) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f7b86f67def70d80fbdc2dbdc21b81f7001e0002c0038000), (unpackWindows 5 3 5 0x25d5025c04b40048000), c384t⟩
theorem c384tll_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tll.values = true := by
  decide +kernel
theorem c384tlr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tlr.values = true := by
  decide +kernel
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1323396313) c384tll c384tlr (by decide +kernel) c384tll_closed c384tlr_closed
theorem c384trl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trl.values = true := by
  decide +kernel
theorem c384trr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384trr.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115436327) c384trl c384trr (by decide +kernel) c384trl_closed c384trr_closed
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42043117018) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 12310245327
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30cbc0e0ccc031000000c3030cf1
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 12310245367
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf003bc0e0ccccf10000c0c00c4c32
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 12310245487
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2730b6f70809cdb7bdc2027200024b9f528000382000a000162809c9e16db200136dc3364004800bcc100130b333652fa80002810000000040000480127e400000008a04004ef70cd9
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x136dee19c004ef7b867025e03c2d5c0049e1663f025e0002b2c004c2db86700016dc2c9c000000b81700010b32c9c0006e16483000005c120c00059964834bea001e05c0006f70b27
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42127048130) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdeedbdc2db3c2dbdc2db800f08598002c0038000), (unpackWindows 4 3 5 0x4bea04bc0048000), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42127048130) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 12310245527
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c833133c4ff13cf00fc00003c030f0031
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff38333033ff0e33c8ff2f03bcce
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 12310245567
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0cff03bf0e0338cf130c8c3c000030000c4f32
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 12310245587
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0e0ccccf10000c3c00c4c32
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 12316653207
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8c32f0c8f0d3fc4c0d00c8f3100c4c31c300000c003300cf00cf1
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333c0f300cc3330c3fcce3c3bf0e303bcf2ffc800ef03bfce
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 12316733207
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3033fc0e0038c0e0cccc3d00c80310003c0033c4c32
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 12326253207
noncomputable def c393tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c03c300fcc03cc0000003c000fc003fc00
noncomputable def c393tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff03f3c0f3f03fcc0f0303f0c0f3303c3c0
noncomputable def c393tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261888) c393tlll c393tllr
noncomputable def c393tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc4f3310fcc4fc310c0c4f0310f0c43331
noncomputable def c393tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c830323c0c8f30d0f3c4f00d3f034ff0d
noncomputable def c393tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c393tlrl c393tlrr
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c393tll c393tlr
noncomputable def c393trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cbff323c3cbf3323f0cbfc323ccc8ff32
noncomputable def c393trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf8f03e3f0f8fff2ff3c8f3f2fcfcbfff2
noncomputable def c393trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c393trll c393trlr
noncomputable def c393trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c330f03c3c0c0f000cc0c3300ccc030f
noncomputable def c393trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cfccf0c33cf0cf0f33c33cf
noncomputable def c393trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c393trrl c393trrr
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c393t⟩
theorem c393tlll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlll.values = true := by
  decide +kernel
theorem c393tllr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tllr.values = true := by
  decide +kernel
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261888) c393tlll c393tllr (by decide +kernel) c393tlll_closed c393tllr_closed
theorem c393tlrl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlrl.values = true := by
  decide +kernel
theorem c393tlrr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlrr.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c393tlrl c393tlrr (by decide +kernel) c393tlrl_closed c393tlrr_closed
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trll.values = true := by
  decide +kernel
theorem c393trlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trlr.values = true := by
  decide +kernel
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c393trll c393trlr (by decide +kernel) c393trll_closed c393trlr_closed
theorem c393trrl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trrl.values = true := by
  decide +kernel
theorem c393trrr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trrr.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c393trrl c393trrr (by decide +kernel) c393trrl_closed c393trrr_closed
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 12326261207
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33ff33033f333f0f83333ccfc0df3c4c0dc0c4000f00003133c4c32
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 12326269207
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3033c33330cbc3e33ccc0df0340310003c0033c7032
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 12326277207
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49f6ecd90272000a93539880eecd90012eb3b3640000002281000000004013998000100cd1a0000a04004800bcb9
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9c9f7bdba0273b75b6e809c80fbdba0272eb6f6e809c80009ae0013bdbb3668d28000382000a000162b31c8007dba
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1303833817) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b6eb27cd1a001dc5c000000b7170000eb3ac9c0006dd64830273bdef6e8000016e4830001675920d39a000068b
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ef7b7670012eb6dd9c0049f7b76700136dedd9c004edd67674e6803bacdc09c9f6eb470272775a34d39880fb767
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116845351) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42106076602) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x37bddb7b3ef6eb6c07dedd6dedd6db8fb73ace01dc002c0038000), (unpackWindows 6 3 5 0x9ca7344e639a340048000), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1303833817) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 2) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116845351) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 2) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42106076602) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 12326301207
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333033fc0d30cbc3e33c400d0003c0000c4c0d
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 12326309207
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c33303ccc3e30c803ef0fbc0d0034c0d00c40003003c0033c4032
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 12326317207
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c8f3f23c03430323c0c833310fcc4003100003f0000c0c430f1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf03c3c00cf0c33c000f0c03c0c333c0f8003300ccc030f
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 12326333207
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc32f0f833333c4c3d0003c0000c7c3d
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 12326341207
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x27277436e809cba1bdba000a0001a28004ef6ecd9cd560000e0809c80009b60012e83b364004800dcb90272000ab3400000022810000000040139980001004e6a0001624004c36ecd9
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x130dedd9c004ef7b76700127741d9d39a800772f027203ba15c004ba1b76700010dbac9c000000d7170000e83ac9c00041d64830273bdef6e800001ae4830001b75920c0006f6eb27
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42080910778) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdee1bdba1b3ba1bdba1b73a0e01dc00340038000), (unpackWindows 4 3 5 0x2729cd40048000), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 2) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 2) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42080910778) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 12326349207
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc43f310c0c7ffc0000c43c31ff303ff00fc303fc0000003f000fcc03f3c0
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccc8ff32ff0c83c323f0c8f3323c0c8ff3d0c0c8fc3d0f3c4f03d3ccf7f032
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c333ccf8f03e3f0f8ff3e3ffc8f3f2fcfc8fcf23c3cbf0f2ff3cbfff2
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3cffcf0cf3c3ccf3f33cf3cf0c33c3f0f0033c330f0303c030f03c3cf0cf
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 819) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 819) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 12326357207
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9cc37bdba0272eb436e809cda1bdba000a0001628004ef6ecd9ab4a0000e0809c80009ae0013683b364004800bcb90272000ab37356800028100000000401399800010000000008a04004c36ecd9
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4ef7b7670013686dd9c004c37b7670272775a15c0006f6eb274e6a03bacdc004bad07670001683ac9f35680077170000002dc5c0006dd6483000005b920c00041d64834e6a0001a2c000436eb27
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42127048122) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdef70deed0d9dd675a1bdba1b75a0e01dc002c0038000), (unpackWindows 5 3 5 0x1394e6b9ab40048000), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42127048122) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 12326397207
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc8f03d0c0c8f0f20ccc43f3100003f000000c430f1
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0033c30cf0cf3c030f3c0f80c3300ccc0f0f
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 12329445207
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9ab217bb2026b0bdeec809a80007aeabca0000e08002800058a026a7642ec8004b20cac900130bb2b2400000022810000000040135780002810012002eac4004deecac9
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4c2f765700137bdd95c0049d9065700017bb249c09a80ec83f0012c85d95c000000b6170000c83249c0005d92483000005b120c00041924834d5e001d85c00042ec927
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41572858802) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x17bde17bb2173b217bb2176320c01d8002c0038000), (unpackWindows 4 3 5 0x26a9abc0048000), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41572858802) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 12335845207
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x26b0bdeec809adef7bb2026ac942ec8002800058a026a0001eb809aca17bb200137bb2b24004ca0cac900130bb2b24000000228100000000402af480002810012002eac5e928000382
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x130bdd95c004def76570012c94195c0005eec927026a764a0fc004ca176570001283249c000000b6174d5e03b249c0005d92483000005b120c0004192483abd2001d85c00042ec927
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1329158161539) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbdef0bde50b9d9264a17bb21764a0c01d8002c0038000), (unpackWindows 5 3 5 0x1354d5f57a40048000), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1329158161539) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 12342245327
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333033cf32f0fbf3e00c4cf1000030c3330c32
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 12342245367
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc8cf13fc4c323f3003100000c03330331
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff8333033ff3e3fcbc3e0cfbcfe
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 12342245527
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff100c433133c43fc00003c033f0ffc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c333033fcfe33c8ff2f0fbffe
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 12342245567
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc320cc4cf13fc4ffc00003c033f0031
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c333033c3fe3fcbc3ef3fbffe
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 12342245587
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3fffef0fbcfe0ccccf13fc4ffc0000cfc00c4c32
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 12614245207
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8c313cc40f1c3033c00003000cc00031
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3330c3c0cf3038f0efccbcf2ffc8033
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 12617493207
noncomputable def c413tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cc4cc3130cc4c031cfc000031030c7330000c0033000f00000000c0033000cf0003f00
noncomputable def c413tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd33334c3cd30334c30d33c340ccd03034000d30034c3f1033c4ccf133fc4cc0d
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c413tll c413tlr
noncomputable def c413trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc38330eccc3b300eccfcb3ff2cf03b30f20fccb3f320cccb30320f0cb3c32ccccb3cf2
noncomputable def c413trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf3333cc3cf3033f3f330033c0ccfccccc03330cccf33cecc33b3ccecff383f33
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c413t⟩
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tll.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tlr.values = true := by
  decide +kernel
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trl.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413trr.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 12617573207
noncomputable def c414tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x31300c43fc00cf0333c0cff003cc0cf30330c00000030c00330003c0
noncomputable def c414tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cf4c0fd00cf4c33d03cf4c3f133fc40cf103cc4c0f1333c4c03d
noncomputable def c414tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c414tll c414tlr
noncomputable def c414trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330e0fc3b300e0cfc83ff20cc3b30320c3c8cffd333f4c3fd0c0c83cf2
noncomputable def c414trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf03ccc00cf3033c03330cccf33cecc33b3ccecff3b3333
noncomputable def c414tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212750) c414trl c414trr
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c414t⟩
theorem c414tll_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tll.values = true := by
  decide +kernel
theorem c414tlr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tlr.values = true := by
  decide +kernel
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c414tll c414tlr (by decide +kernel) c414tll_closed c414tlr_closed
theorem c414trl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trl.values = true := by
  decide +kernel
theorem c414trr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414trr.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212750) c414trl c414trr (by decide +kernel) c414trl_closed c414trr_closed
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 12620693207
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb03230c80f1000030000c43cd
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccf33fccf0ec3cb3f23038333
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 12620773207
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb03230cb3320cc40f100003c000c43fd
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fcc0cf3038f0e33cb3f23fc8333
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 12630245447
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8c32f0c8f3230c4f31000003c00c40f1
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0c3c0cf333c033ffc8c0e3c38333
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 12646253207
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4c0d30c7fc000c4f31f303f00c303c000003000cc033c0
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0c3c0330ccc0cf30fbcf2ffc8f3230cbc32fcc8f3e
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 12646261207
noncomputable def c419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c4ccf1f03c700f1303c40cf1300c40031c00c4f0c000000f000fc30000f1
noncomputable def c419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330d3cc37c30dc0c34c30d0cc34300dcc034fcf10f3c73cf1ff3c4030d
noncomputable def c419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c419tll c419tlr
noncomputable def c419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfb333e0c0f83032cc0cb303e3f3343ccdcf334cccd033370ccdf3337fccd
noncomputable def c419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cff033c00cf3cccff333c033fc3330cccf0333fccf8033330ccf3333
noncomputable def c419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c419trl c419trr
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c419t⟩
theorem c419tll_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tll.values = true := by
  decide +kernel
theorem c419tlr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tlr.values = true := by
  decide +kernel
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c419tll c419tlr (by decide +kernel) c419tll_closed c419tlr_closed
theorem c419trl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trl.values = true := by
  decide +kernel
theorem c419trr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419trr.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c419trl c419trr (by decide +kernel) c419trl_closed c419trr_closed
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 12646301207
noncomputable def c420t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf3cf83333cc8f0d30c8c3e003403103c7f000003c00f300c0d
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  decide +kernel
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 12646317207
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c333003cf3e3cc8c3e00ccf0d03c4c0df300000f003f0000c4c32
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 12646333207
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf30f8c323cc8f3e30f403103c7f000003c00f300f3d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 12646341207
noncomputable def c423tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x41c9281016fb7430e000000022810000d724a0405b9dd0c3800000000402ab98000100016e00370e005bc1d0c38
noncomputable def c423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800068a016b074178405aedd05e15d560000e0805a800d5e12d56000ab3400281b8add000ae862b7405a9dd05e1
noncomputable def c423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936281236873) c423tll c423tlr
noncomputable def c423trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x41d0717000006b920c0003a0e48300000035c5cb55ba0edc2000ae83ae98b5580009b62d5603bb708b55bb6edc2
noncomputable def c423trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaedba15cb5580ee857000ae83a15c05ac1db72faaea001dcbc05a9dd072f016a776dcbc05aeddb72f
noncomputable def c423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115148567) c423trl c423trr
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672852902) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6ddb83b6776f6e841d03ba0edb9d0701ae01dc00340038000), (unpackWindows 5 3 5 0x5575016a5aac0028000), c423t⟩
theorem c423tll_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tll.values = true := by
  decide +kernel
theorem c423tlr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tlr.values = true := by
  decide +kernel
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936281236873) c423tll c423tlr (by decide +kernel) c423tll_closed c423tlr_closed
theorem c423trl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trl.values = true := by
  decide +kernel
theorem c423trr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423trr.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115148567) c423trl c423trr (by decide +kernel) c423trl_closed c423trr_closed
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672852902) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 12646349207
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80f130f4f3df303fc00003c00fc00031
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3330c3c0cf30f8f3efccbcf2ffc8033
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 12646357207
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3230f8ffd3cf4cfd30c803103c7f000003c00f300c3d
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fccff03cf0ffc3fcf3003c33300cfc33fcccc0f
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 12646397207
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc0cf30f8c323cc8f3e30f403103c7f000003c00f300f3d
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 12649445207
noncomputable def c427tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb3a80ecbc2000ac832698b3a80007ae000a0001628059dd90ab1abca0000e08002816c9a601667642ac400041892810166002eac400000022810000000040275780002810000b624a04059c190ab1
noncomputable def c427tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x167065d95c059dd976570166764195c002b20c84f000acbb213c0599d976570001764185c000000b6170001064185c000320c4832ceacbb2f08000016c4839d5e001d85cb3a80ec83f
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 771670199234) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5d97832e765eec841903b20cbb1906016c01d8002c0038000), (unpackWindows 5 3 5 0x167501673abc0028000), c427t⟩
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  decide +kernel
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  decide +kernel
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 771670199234) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 12652645207
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8f32fcc8c32000003103c7c32
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c0cf333c33330f8f3e00cc30f
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 14339109267
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc800dc0340310000c003033031
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff03f03fccc330c80c3c30c03f
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 14467045267
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200c703230c830c00003003030f0c
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0f3f203cb0f20fc8cc3
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 14531093267
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ffcfc8f32c3c8cc330c830dc0c8f0c0000c0c00c7332
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 14531101267
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ffcfc8f32c3c8cc330c830dc0c8f0c0000c0c00c7332
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 14531117267
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff330cfc3cfc8f32c3c800330c830dc0c8f0c0000c0c00c7332
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 14531133267
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c8c32330c0310000cc0303033d
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 14531157267
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc32330c33d0000c0c00c7032
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 14601445267
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ff30e303830e330c0f1c0c80310000c0cc0c4c32
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 14607845267
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc8c320cc80310000c0c3c33032
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0c0c3c3cb3f20c38cc3
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 14614245267
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ff0c3b0f2cfc8cc3cccb03230c8f0c0000c0c00c4f32
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 14617445267
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ff0c3b0f2cfc8cc3cccb03230c8f0c0000c0c00c4f32
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 14623845267
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3332c0c8c320cc80310000c0c3c30032
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc33f0c003c3cb3f20c380c3
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 14633445267
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233c7cf1c0c80310000c0cf033c31
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff30c0ff33fff3ef0f833e3cf8cc3
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 14639845267
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc33e330f0320000c0c00c4c32
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 14659093267
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80310c34c0c0000cc03f00f0c
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfc30cff3f2ccc8f32c3c8cc3
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 14659101267
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c80310c34c0c0000cc03f00f0c
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcfc30cff3f2ccc8f32c3c8cc3
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 14659109267
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c830d00cb0323030f0c0000cc03f00031
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc33f0c33f000c3033ccb0f2cfc80c3
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 14659189267
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc833dc0c8c323030f0c0000cc03f00031
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c33f0c33f000c30303cb0f2cfc8cc3
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 14659197267
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc833dc0c8c323030f0c0000cc03f00031
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff330cfc30cfc303c3cb3f2000c0c3
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 15110245267
noncomputable def c448tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f33c3cc0c03003ccc0f33c3c00003303c00000003c030f03000c
noncomputable def c448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc4ff3133cc7cf310fcc7003103cc7f3ccccf30f3cc000c70f31
noncomputable def c448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c448tll c448tlr
noncomputable def c448trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033800f30033b00ce3033b33f23cfc83032000c8c0320cfcbf3f2
noncomputable def c448trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffc0fffc3ffc00ff0c3cf30f3c03fccfff
noncomputable def c448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c448trl c448trr
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c448t⟩
theorem c448tll_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tll.values = true := by
  decide +kernel
theorem c448tlr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tlr.values = true := by
  decide +kernel
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c448tll c448tlr (by decide +kernel) c448tll_closed c448tlr_closed
theorem c448trl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trl.values = true := by
  decide +kernel
theorem c448trr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448trr.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c448trl c448trr (by decide +kernel) c448trl_closed c448trr_closed
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 15116645267
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3333ccc0f30c3ccf0f33c3c00c03303c00000003c030f0003cc
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc400320fcc73f313fcc70f3133cc70031fcf30003103cc7cf31
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033800f30033b00ce3033bf3f20003b33f20c0c833f23cfcb000e
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffc0fffc3ffc00ff0c3cf30f3c03fccfff
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 15126245267
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8031c0c8f0c000030030303cc
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf33fcc0ce3ccb0f2cfc83ce
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 15129445267
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30323cc7f31f0c403130c43313f33ccc0f33c0c0000c0c3333fcc
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff33cc0cec33bcf2f0c8cf2c03bcf3
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 15132645267
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f3230c8331c0c83323f30ccc0f30c0c00003c03c30031
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff33cf3ce03ccff3c33b30e0338ff233cb3f2c0383ce
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 15135845267
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f30ccc0f30f0c00000c030300cc
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcb0f233cb3320cc703230c8f32
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c453tll c453tlr
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff303fcf3330cc33333cf3cec3383cecc3800ec03830e0338033
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 15142245267
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe33cc0310000c0c0f33032
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 15148645267
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbfcc00c70310f333cc0000c0cf030fcc
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3f8cf3f0c8c3e03fbcf3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 15164645267
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233c80310cc703233303cc00003c03030fcc
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf30fcc0ffc3f83fe3fcb03e03fb3fe
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 15167845267
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3233c80310cc703233303cc00003c03030fcc
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3f33fcc0ff0ffb3fec0f80fec3f8cf3
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 15171061267
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff03230c8cf300340cd0000c0c00c43cd
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 15171077267
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3233cc3cd0000c0c00c7032
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 15171093267
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccff3c3cb3323ccb3f2c0c80310f34c0c00003003c30c32
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 15171141267
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f40310000c0cf033c31
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3cc0ff33ffc32fff703230c8cf3
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 15171157267
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3ccc3233cc0fffff43fd3ff7c0c0000c0c00c7032
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 15247845267
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3ce33cf0320000c0c00c4c32
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 15254245267
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccff3cfc8f32c3c83ce30c8031c0c8c0c00003003c33332
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 15263845267
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230cb3323cc80310000c0c3c33032
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f33fcc3330fcb3f20f38cf3
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 15279845267
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3cfffe33cc0ff0ffb03230cbc0c0000c0c00c4ffe
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 15305445267
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc038cf3c3ff031c0c8ccc0000c0c00c4c32
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 15337445267
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cb03130c70323333ccc0000c0cf030031
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff33cfcf303ffcff
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 15343845267
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03fcc3333cf0ff30cb031c0c8ccc0000c0c00c703e
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 14294245287
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0c4c31f0c7c0c00030003030031
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fc0c3f0c800ec00f0c3
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 14332645287
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcb00320c0c8c0f20cf3333cc00000300ccc0300031
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffc00ff303fc0fff3030c33c3c00f8c0fe3000f33c3
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 14467109287
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0c3c30f00330c8f32cc0c00d3c300313c0000030003003030032
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 14467189287
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4f0c00c4f000000c000c00c0c
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c3cf0f3033cc80f2c00f0c3
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 14595045287
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc00c0ff00c40003030c32
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 14659109287
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc800d00c8c323030f0c0000c003c00031
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff030f0c300ff303c00cc030c0cf03
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 14659189287
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803d30c8f323030f0c0000c003c00031
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c3cf0c03fcc0cf03c00cc030c0f0c3
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
