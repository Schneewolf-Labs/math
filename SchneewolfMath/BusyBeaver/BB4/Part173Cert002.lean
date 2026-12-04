import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part173
noncomputable def c211M : Machine 4 := unpackMachine4 14683901217
noncomputable def c211tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0fcf0ff3c0f0f03fcc3ff30fc3c0f3303f0c3fc30fc0c000300c0c0f0300f0c3f330
noncomputable def c211tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f334f0cd0f33400cd03c343f0d0c334030d003c40c0d030c4fff0fffc0003100cc4330d
noncomputable def c211tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c211tll c211tlr
noncomputable def c211trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00c30033c00c300e0f3c8000e0f0383f320f0c83332000c8f3cd0ff34ffcd0c0c830f2
noncomputable def c211trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3f3ccfc3f3f3f0fcf03f0f0fc333f000fcf3c33ff0cf0c33cc0cff033f30c303f
noncomputable def c211tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64515) c211trl c211trr
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c211t⟩
theorem c211tll_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tll.values = true := by
  decide +kernel
theorem c211tlr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tlr.values = true := by
  decide +kernel
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c211tll c211tlr (by decide +kernel) c211tll_closed c211tlr_closed
theorem c211trl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trl.values = true := by
  decide +kernel
theorem c211trr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211trr.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64515) c211trl c211trr (by decide +kernel) c211trl_closed c211trr_closed
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 21211877217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3403233340f10fc43cd3fc3cf00fc3f3000c3c3033c3ff0
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc0ff33fc3fcfce30ccf0e303830e3338f33
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 23771877217
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe3038cf23f340323fcbff003c7f3000c3c30f3c0ccd
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ffffff0ffccfff3ff3fcf33c0fcfce3c38cce30cfc3f
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 731893257
noncomputable def c214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c800e30380f100c3c300c30ccd
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c214t⟩
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  decide +kernel
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 731893297
noncomputable def c215tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7c8000bb001f3a7eaec0149807a7a89aa7a7e9ea0149e9fa7a800000bea8700006afaa1c000000006026a480001809aa600014326a9807a7a8
noncomputable def c215tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa4d43d3f5355350003d25a4d4000f4955350f4fd4d0527a7e957000000032819aa7a7e94f000069fa7d0052600015700003f4f281
noncomputable def c215tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840426812) c215tll c215tlr
noncomputable def c215trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3f4c816000ba7e98f80006990382000a0001838000000c816000e005f594003bf57d6554d4fd3f5369353f4fd4d0028fd3f5340000190382
noncomputable def c215trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x28fd5e7ad5353f4f9eba4d4fd3e7ac00a00179eb54d4000e7ad5350f4f9eba4d4000120c003800ccc3000efd3330e9350f4f9eb
noncomputable def c215tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457336091779) c215trl c215trr
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2700410189) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x34fd007a7eae005dfa78f4f7e9800300018000), (unpackWindows 7 3 5 0x50149cd53a4d4a9a80038000), c215t⟩
theorem c215tll_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tll.values = true := by
  decide +kernel
theorem c215tlr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tlr.values = true := by
  decide +kernel
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840426812) c215tll c215tlr (by decide +kernel) c215tll_closed c215tlr_closed
theorem c215trl_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trl.values = true := by
  decide +kernel
theorem c215trr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215trr.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 2) c215tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457336091779) c215trl c215trr (by decide +kernel) c215trl_closed c215trr_closed
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 2) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2700410189) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 731893357
noncomputable def c216tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c216tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034031fc33cccff300f1
noncomputable def c216tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c216tll c216tlr
noncomputable def c216trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803230c8fcdfc34ccdf337fcd
noncomputable def c216trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333038f0e30ccf33
noncomputable def c216tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c216trl c216trr
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c216t⟩
theorem c216tll_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tll.values = true := by
  decide +kernel
theorem c216tlr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tlr.values = true := by
  decide +kernel
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c216tll c216tlr (by decide +kernel) c216tll_closed c216tlr_closed
theorem c216trl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trl.values = true := by
  decide +kernel
theorem c216trr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216trr.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c216trl c216trr (by decide +kernel) c216trl_closed c216trr_closed
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 731893397
noncomputable def c217tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7cf0ffc030c0cc0f3000c0c30f0c3f30
noncomputable def c217tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333c3803330cc00e3334fcd00c8c0e
noncomputable def c217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c217tl c217tr
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c217t⟩
theorem c217tl_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tl.values = true := by
  decide +kernel
theorem c217tr_closed : every (GhostNGram.checkLocal c217M c217S 1) c217tr.values = true := by
  decide +kernel
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c217tl c217tr (by decide +kernel) c217tl_closed c217tr_closed
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 731893457
noncomputable def c218t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e30cc0320038c0e03c4cf100c3c300cf0ccd
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c218t⟩
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  decide +kernel
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 731893497
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfc3333ccc0e00c800e30ccccdfcf00f10cf0030f0c3c3c3cf3ccd
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 731901237
noncomputable def c220tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c220tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c220tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c220tlll c220tllr
noncomputable def c220tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4031c0c73ccc333ccc0f33fcc
noncomputable def c220tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c220tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c220tlrl c220tlrr
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c220tll c220tlr
noncomputable def c220trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334f0dfc3430dc034c0df03730d
noncomputable def c220trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbc323ccb0323f37fcd00c8c32
noncomputable def c220trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c220trll c220trlr
noncomputable def c220trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3338f0efc3830ec038c0ef03b30e
noncomputable def c220trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333f3bfce30ccf33
noncomputable def c220trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c220trrl c220trrr
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tlll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlll.values = true := by
  decide +kernel
theorem c220tllr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tllr.values = true := by
  decide +kernel
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c220tlll c220tllr (by decide +kernel) c220tlll_closed c220tllr_closed
theorem c220tlrl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlrl.values = true := by
  decide +kernel
theorem c220tlrr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlrr.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c220tlrl c220tlrr (by decide +kernel) c220tlrl_closed c220tlrr_closed
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trll.values = true := by
  decide +kernel
theorem c220trlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trlr.values = true := by
  decide +kernel
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c220trll c220trlr (by decide +kernel) c220trll_closed c220trlr_closed
theorem c220trrl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trrl.values = true := by
  decide +kernel
theorem c220trrr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trrr.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c220trrl c220trrr (by decide +kernel) c220trrl_closed c220trrr_closed
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 731901257
noncomputable def c221tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x55d9003555803d7640003560055d981a415803d7660690560055d900000a740000000000c0051c9000003000077c000074c055d90000d580
noncomputable def c221tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d76555555600f5d9415555801576555555600f5d90d55558015765a4155600f5d969055580157643555560055d941555580
noncomputable def c221tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 270312360203648) c221tlll c221tllr
noncomputable def c221tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x760687400005606901564a1400e06875764a0e0690150000000031404000081a4050100001d81a1404000042069015
noncomputable def c221tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1555606974000541581a5d5d93d0560697400050d581a5d1576606903ca455d95606903d00015a4206975764f0d581a5d
noncomputable def c221tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 177326314807333) c221tlrl c221tlrr
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411535176369409) c221tll c221tlr
noncomputable def c221trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x193d7415560650055c3555819593d70d5560650055d055581940157690560650055e0690819401570035606564f5c00d5819593d769056065
noncomputable def c221trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x5d93c381a5d0800000003121600014381a5d08000000c4870264f5d5555819400070007607d64a1400001c08000500000c0e
noncomputable def c221trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1474605441125) c221trll c221trlr
noncomputable def c221trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x64f5c00e065ac000700031f4b0055c00e065ac000501d8176a5d93d081a5d080005560697425d93d581a5d08a14700000903
noncomputable def c221trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x55c001d660c01575558196b64f5d556065ac01574158196b64f5da42065ac01570d58196b64f5c356065ad93d74158196b
noncomputable def c221trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1474935921003) c221trrl c221trrr
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22582564674) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 411558083041885) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x7605558105600d581a42000380001d56069081a0e06955554155435556905400d581a40000c0000c0000), (unpackWindows 10 3 6 0x1576593d70055d764f5d928a1470001d9285000140000), c221t⟩
theorem c221tlll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlll.values = true := by
  decide +kernel
theorem c221tllr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tllr.values = true := by
  decide +kernel
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 270312360203648) c221tlll c221tllr (by decide +kernel) c221tlll_closed c221tllr_closed
theorem c221tlrl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlrl.values = true := by
  decide +kernel
theorem c221tlrr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlrr.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 177326314807333) c221tlrl c221tlrr (by decide +kernel) c221tlrl_closed c221tlrr_closed
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411535176369409) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trll_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trll.values = true := by
  decide +kernel
theorem c221trlr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trlr.values = true := by
  decide +kernel
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1474605441125) c221trll c221trlr (by decide +kernel) c221trll_closed c221trlr_closed
theorem c221trrl_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trrl.values = true := by
  decide +kernel
theorem c221trrr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trrr.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1474935921003) c221trrl c221trrr (by decide +kernel) c221trrl_closed c221trrr_closed
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 2) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22582564674) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 2) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 411558083041885) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 731901277
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400f100c37c30d030c4fc31000c0f030fc033fc31
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cc3033cc0ccf0f3fccc8000e000cbc0320ccc8300e
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 2) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 2) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 731901337
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0cf033cf000c3c30fcc3ff0
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc34c0df0340f1f333fcc00c400d
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803230c8fcdfc34ccdf337fcd
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333038f0e30ccf33
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 731901357
noncomputable def c224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13037cccf033f0cf3c0030f0c3f30ffc3fcc
noncomputable def c224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333c38c333ccc00e30c8f32ff34ccdf334fcd00c8c0e
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c224t⟩
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tl.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 1) c224tr.values = true := by
  decide +kernel
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 731901377
noncomputable def c225tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf333c0cfc33cf000c3c30fcc3ff0
noncomputable def c225tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3430d3c34c0d00c40f10037c0d
noncomputable def c225tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c225tll c225tlr
noncomputable def c225trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3038f320038032f334fcdff34c32
noncomputable def c225trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333c3bf0e30ccf33
noncomputable def c225tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c225trl c225trr
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c225t⟩
theorem c225tll_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tll.values = true := by
  decide +kernel
theorem c225tlr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tlr.values = true := by
  decide +kernel
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c225tll c225tlr (by decide +kernel) c225tll_closed c225tlr_closed
theorem c225trl_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trl.values = true := by
  decide +kernel
theorem c225trr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225trr.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 1) c225tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c225trl c225trr (by decide +kernel) c225trl_closed c225trr_closed
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 731901437
noncomputable def c226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13037cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333c38c333ccc00e30c8f32ff34ccdf334fcd00c8c0e
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c226t⟩
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  decide +kernel
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 731901457
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1576555555601764b00000501157650395560055d90d55558015764e555560055d90000d58015765a40e560001df00001d300000000000c0051c9000003001576400002dd055d900355580
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x540e81a5d0001435606974000001d81a1d2c51c0003809455d981a40e2d00000e81a405400005606901500002069014040000760685015d92c381a405592c500381a1d
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x14000030380000000312160001c001d81f592c5000007020000003121c0801570d5560650055ce5558194015700356065000155560697401576903a0650055d03958194015755556065
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1575558196b0055c001d660c015740e8196b0055c356065ac01573958196b2c51c0000240c000700031f4b00014e81a5d080005560697420001407605da801570038196b
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21710149442) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22436911709) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x1d81556039580356040e8000e000075581a3a068381a55554e5550d555039500356069069038000c0000c0000), (unpackWindows 8 3 6 0x1576401575d92cb1470001d92c5000140000), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 2) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21710149442) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 2) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22436911709) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 731901477
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x55d939555580157655555560055d90035558015765a395560055d90d5555801576400002dd055d90000d5800000000000c00b1c9000003000077c000074c055d981a39580
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x50d581a5d00014e560697592c70000e02515764381a38b4000568e81a5d00001581a4055764b00381a1d000020690140400007606850100000e81a4054000001d81a1d
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x500000c0e00000000c485800070007607d5d92c00001c08000000c487020055c355581940157395560650055e068e81940157003560650055da3958194015755556065
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1575558196b0055c001d660c015768e8196b0055c356065ac01573958196b64b1c0000240c000700031f4b00014e81a5d080005560697420001407605da801570038196b
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21710149442) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22906673757) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x76055580e5600d581a3a000380001d56068e81a0e069555539554355568e5400d581a38000c0000c0000), (unpackWindows 7 3 6 0x55d90055d764b64b1c0007000140000), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21710149442) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22906673757) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 731901497
noncomputable def c229tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc501157660395560055d939555580157655555560055d900000b740000000000c0192c9000003000077c000074c055d90e039580
noncomputable def c229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14e560697455d900380e2d0001603a06974000001d81a1d00001d81a140400003a06901500001581a4055764b0000e025
noncomputable def c229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2175010049) c229tll c229tlr
noncomputable def c229trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xc4858000000c4870200014000030380157555560650055c380e8194015780e560650055ce555819400070007607d
noncomputable def c229trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x55c001d660c01573958196b0055d556065ac000700031f4b00015581a5d08000501d8176a5d92c0000240c015780e8196b
noncomputable def c229tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22448346946) c229trl c229trr
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22906673757) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 6 0x76055580e56080e8000e000075581a3a06955553955603950e038000c0000c0000), (unpackWindows 6 3 6 0x1576401575d92c0007000140000), c229t⟩
theorem c229tll_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tll.values = true := by
  decide +kernel
theorem c229tlr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tlr.values = true := by
  decide +kernel
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2175010049) c229tll c229tlr (by decide +kernel) c229tll_closed c229tlr_closed
theorem c229trl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trl.values = true := by
  decide +kernel
theorem c229trr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229trr.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22448346946) c229trl c229trr (by decide +kernel) c229trl_closed c229trr_closed
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22906673757) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 731901537
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3c03f000c3c30fcc3ff0
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d0034c0df0340f13ff3ffc00c43f1
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038c323cc800e3f37fcdfc34ccdf334032
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc333c38cce3f3bc33
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 1) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 1) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 731901557
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d00c40f13037cfcf0f3f3cf3c0030f0c3f30ffc3ffc
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333c38c333ccc00e30c8f32ff34ccdf334fcd00c8c0e
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 1) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 1) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 731901577
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f3cf3f3ffcf3c3ff000c3c30fcc3c3c
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdfc34ccdf33430d0034c0df034f0d
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c3800e00c8c323cc8c0e
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc33f338fceff3bc33
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 1) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 731909217
noncomputable def c233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf333c38c333038032003830e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  decide +kernel
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 2011917217
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff003c43f103c3cf000c3c30fcc03f0
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfce30ccf330c38f0e00c800e3038cce
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 3291917217
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0038c0e30ccccd00c3c3003c4032
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 4571917217
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8032c0c8c32c3c4ccd00c3c3003c7ccd
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f30cfc33003b00e3038c0f
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 8411917217
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30ccf3330380320038f0e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 10971917217
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f30ccf3330380320038f0e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 16091917217
noncomputable def c239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330cfc00e303bc0e33c4ccd00c3c3003c4032
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c239t⟩
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  decide +kernel
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 17371917217
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8032f0c8ccd00c3c3003c7ccd
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc330038c0e30cfc3f
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 21211917217
noncomputable def c241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10fc4ccd03c3cf000c3c30fcc3ff0
noncomputable def c241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f38c333cccf0e0038c0e0c38cce
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tl.values = true := by
  decide +kernel
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 1) c241tr.values = true := by
  decide +kernel
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 22491917217
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30ccf3330380320038f0e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 23771957217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38cfd3ff4032f3c3ff000c3c30fcc00f1
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff3f38c330c38f0e3338f33
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 731973257
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f43cc03c43f1f3c03f000c3c30fcc3ff0
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccccce3f38c33303830e3ff40320038f0e
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 1) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 731973277
noncomputable def c245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8c32f3f70f133f4032ff333cc3f33c0c00c3c300f300f1
noncomputable def c245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccc33033b0cef0cc00ec038f320ccb332fcc8c0e
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c245t⟩
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tl.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 1) c245tr.values = true := by
  decide +kernel
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 731973397
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfdffc03cc03c7cf00fc3f3000c3c3033c0ff0
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3333ccccce3f38c33303830e3ff40320038f0e
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 731973457
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c800e30380f100c3c300ff0cfd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 731973477
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd0ff00f133f7cf000c3c30fcc3ff0
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccfce30ccf0e0038c0e0c38cce
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 731981217
noncomputable def c249tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03c43f133f7cf000c3c30fcc3ff0
noncomputable def c249tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333338fce30cc30e00c800e3038f0e
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c249t⟩
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  decide +kernel
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 731989237
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f4ff1ffc43f133c7cf1cfc40f1cf33fccf333f0c03330cc0f330f1
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3bc0e0c3b00efcc800e303b332f0c8332c0c8ffdfff403230c8f32
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3ff3b3ce3f3bccefc38cce0f38c33
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 731989277
noncomputable def c251tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaeb89de702abac2779c0aaeb79de702aba80779c000000000602aba800018001ea0002682aba82779c0
noncomputable def c251tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaaeb884dd72abade1375c01eb884dd72aba801375caaeb8862702aba800375c01ea004dd7007ade1375c
noncomputable def c251tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936379902400) c251tllll c251tlllr
noncomputable def c251tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf784ef557558003bd5000e004ef54000000328101eb0c42782abac3109e03d56000ef5407acef09e001ea3bc2782aba8ef09e001eb0c4dd72aba8ef375c01eb3bcdd72abacef375caaeb0c4dd72abacef09e0
noncomputable def c251tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32899020636) c251tlll c251tllr
noncomputable def c251tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d573bcef557558ef3bd53d573bcef55755e213bd55d57784ef54003e213bd53d57884ef54f558ef3bd5
noncomputable def c251tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9de079757000040e0000002185800043103825d570c4ef54000010c38200013bc0e08002800040e
noncomputable def c251tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053813717973) c251tlrll c251tlrlr
noncomputable def c251tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaaea00216eaabae21882e01ea00216eaabade1882eaaeb89de0b807ade1882e01eb88620baabade7782eaaeb09de0b807ade7782eaaea01de0b80005e1881e0001886207807a807782e01eb09de0b807ae27782e
noncomputable def c251tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69695518) c251tlrl c251tlrr
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053842029525) c251tll c251tlr
noncomputable def c251trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1eb0c216e807acee85baaaeb3ba16e807a8ee85baaaeb78216e807ae2085baaaeb88216eaaba8ee85ba
noncomputable def c251trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d5d0c411397574ef044e3d5d0c411397570ef044e3d5c0001139757000044e3d5c3bc1138f574ef044e
noncomputable def c251trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936351524282) c251trlll c251trllr
noncomputable def c251trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d563bc31580038ef0c563d563bc3158f57621844e3d5d78611397575e1844e5d5d8861138f57627744e3d5d79dd1397575e7744e3d5d09dd139757007744e3d5c09dd139757027744e5d5d09dd139757627744e
noncomputable def c251trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1054146524238) c251trll c251trlr
noncomputable def c251trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d563bc2a8cf558000aa35d560002a8cf55c310c563d573bc3159755cef0c56000f0c43159755c310c56
noncomputable def c251trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d5609dea8d7558077aa33d5609dea8d755c310aa33d573bc2a8d755cef0aa33d570c42a8cf558077aa3
noncomputable def c251trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514862243) c251trrll c251trrlr
noncomputable def c251trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf8862b0c003e277ac3000f7862b0c003c277ac3000e0022acc0038277ac3000f79deb0cf55e218aa33d577862a8d755de18aa33d5789dea8d755c277aa33d5779dea8d755de77aa35d5789dea8d755e218aa3
noncomputable def c251trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053813078691) c251trrl c251trrr
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022299222) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32981943738) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x18862f0c6277bcef09dc13b807786273bcc779e213bc26004e1884ef01de000200018000), (unpackWindows 6 3 5 0x2aba80f55d567aac0038000), c251t⟩
theorem c251tllll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tllll.values = true := by
  decide +kernel
theorem c251tlllr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlllr.values = true := by
  decide +kernel
theorem c251tlll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936379902400) c251tllll c251tlllr (by decide +kernel) c251tllll_closed c251tlllr_closed
theorem c251tllr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tllr.values = true := by
  decide +kernel
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32899020636) c251tlll c251tllr (by decide +kernel) c251tlll_closed c251tllr_closed
theorem c251tlrll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlrll.values = true := by
  decide +kernel
theorem c251tlrlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlrlr.values = true := by
  decide +kernel
theorem c251tlrl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053813717973) c251tlrll c251tlrlr (by decide +kernel) c251tlrll_closed c251tlrlr_closed
theorem c251tlrr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlrr.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69695518) c251tlrl c251tlrr (by decide +kernel) c251tlrl_closed c251tlrr_closed
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053842029525) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trlll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trlll.values = true := by
  decide +kernel
theorem c251trllr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trllr.values = true := by
  decide +kernel
theorem c251trll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936351524282) c251trlll c251trllr (by decide +kernel) c251trlll_closed c251trllr_closed
theorem c251trlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trlr.values = true := by
  decide +kernel
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1054146524238) c251trll c251trlr (by decide +kernel) c251trll_closed c251trlr_closed
theorem c251trrll_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trrll.values = true := by
  decide +kernel
theorem c251trrlr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trrlr.values = true := by
  decide +kernel
theorem c251trrl_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514862243) c251trrll c251trrlr (by decide +kernel) c251trrll_closed c251trrlr_closed
theorem c251trrr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trrr.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053813078691) c251trrl c251trrr (by decide +kernel) c251trrl_closed c251trrr_closed
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 2) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022299222) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32981943738) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 731989337
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333fccf030f0cfc33ff00033f3000c3c30f3c0c0c
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333ccc00e303803233f4ffd0cc8f0e
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 731989357
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f4f3df333fcc03c7ff0f033f3000c3c30f3c3f0c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30f38c333cccc0e3c383323ff403200380ce
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 731989377
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f7f0cf333fccf3c3ff000c3c30fcc3c0c
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc333ccccf33038f0e00c833200383ce
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 731989437
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd33f7ffc03c7cfdfcf3ff0f0f3f3000c3c30f3c3cfc
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330ccfceff38f33fc3830e3c38c0e0cc800ef0383ce
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 731989457
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f43cfdfc0f7fc3dfccf4f0fc3f3f0fc30000c0f0303ccc000f1
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc33f33f33803ce0c0cc3c0e0cc38300e03cc8000e03038f0ce
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 731989477
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0cc33f3fc038300e3c03803ce03cc830fd000c8f0fc000c0f030003c4000e
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 731989537
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1fff00f10ff0cfcf3f0ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc3ce3f38f333c38c0e0c383323ff40320038cce
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 1) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 731989557
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccc3333ccc0e0cc800e0f38ffd03c4cfdf3f0030f0c3c3cfff0032
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 731989577
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffdf3f3ffc03c7ff0f0f3f3000c3c30f3c3f3c
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff33f38c333cccf0e3338c0e0cc800e0c383ce
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 8411997217
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cc333cccc0e00c800e3c38cfdffc00f1fcc0030f0c0330f3c0ffd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 9691997217
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff403230f4f3d33f7ff00cc7f3000c3c30f3c00f1
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffcffc3c0cff33cc333cccc0e3fc800e3c3bc0f
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 16091997217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0038c0e30cccfd00c3c3003c4032
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 17371997217
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203c4cfd3ff7cf000c3c30fcc3ff0
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc333ccccce303830e3c38fce
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 18651997217
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fcc0e00c800e33f4030f0c00f1f3f4c33
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 21211997217
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40f10fc4cfdf3c03f000c3c30fcc3ff0
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f38c333cccf0e0038c0e0c38cce
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 22491997217
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c43f133f7cf000c3c30fcc3ff0
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f38c333cccf0e0038c0e0c38cce
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1051877257
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3800d0c3403203300f100c00f00fc03f1
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3333ccc0f33f380330c38f0e3338c33
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 2331845357
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc0f3038cf2003bc0ef3c40f133c40cc00c30300cc4032
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 4891845357
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcbf331003c40331000c000ccf0330f331
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03f30333c03c300e0c3cbf0f2000383033
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 11291845357
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c00e3038c3303c403200c00cc0cc4cf2
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 12571845357
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303803233c800e0cc40f100c00f003303f1
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f003cc0ff03cc333c38cce00ccf33
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 24091845357
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3ccfc3f333830e3c38c33003803233c833100c00cc03c4c0e
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 25371845357
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303830e33c8ff200380f10fc40cc00c03f00cc4032
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f3f0fcc333338fce3ccff3f
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 1051901437
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c400d3037ffc33f3cfc3ff0031
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf32ff3403230cbccd3c37f0d3334fcd
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc333038f0e30ccf33
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 1051989437
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c43fc03f0cfcf3f0ffc
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc38c0ef0383323ff7ffd00c800e
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cffcefc383ce3f38c33
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 6171845577
noncomputable def c277tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03f000c00f0c3c33f0
noncomputable def c277tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7ffc0ff33fc3ff00f1
noncomputable def c277tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c277tlll c277tllr
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbff100cb032f0cbf32
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c277tll c277tlr
noncomputable def c277trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3bcce0f3bf0e0c3b30e3c38cce
noncomputable def c277trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fccfc33ff3803330cc333
noncomputable def c277trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c277trll c277trlr
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277tlll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlll.values = true := by
  decide +kernel
theorem c277tllr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tllr.values = true := by
  decide +kernel
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c277tlll c277tllr (by decide +kernel) c277tlll_closed c277tllr_closed
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trll.values = true := by
  decide +kernel
theorem c277trlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trlr.values = true := by
  decide +kernel
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c277trll c277trlr (by decide +kernel) c277trll_closed c277trlr_closed
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 15131845577
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff30ccf333c38c0e0c38cce0fc80f100cbf3c00c3c3c03f000e
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 2395901217
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc0f3038cf2003bc0e0334cf1f3c433100c303003c4032
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part173
