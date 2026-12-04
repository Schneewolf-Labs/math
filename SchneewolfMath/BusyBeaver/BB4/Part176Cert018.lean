import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def c1474M : Machine 4 := unpackMachine4 744773337
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c67b6edb6005580002810156ddda8f0ab7edbbb447c6601edb600005a98a142aca01eec70000531418000000000600a74800018001563dda850002eed4c2c
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5be23dda74d6f8b7769d3000b4c51638ab7eed48e2594e000120c055da987d12aca0000e096f88f6ddcd00018a0ca056538003da55be2ddb7734002800058e
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1b6ec03dda986eec3dda98a6ed46eda3db40018000), (unpackWindows 7 3 5 0xb7c4ab780ab594e55940028000), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 2) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 744773357
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001268ca04002b64f92c000af93e4b005580002810000f934600ab2807581c00000000600a7480001800000d934600002d60d92c
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x594e000120c002800058e000ad935638002be4d58e015706c9ed4055c9f27b5000106c9a5400049f2695594e000ea94ab28000382
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22966634133) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1d64f941b21d60f93db27be4d6c9b58340018000), (unpackWindows 5 3 5 0xab594e55940028000), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22966634133) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 744773377
noncomputable def c1476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d3fc7ff133c7c3103c7cf13f33ccc0f33c0c00c3c303333fcc
noncomputable def c1476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3fffbf3ef3fbc330cf8c3ef0fbc32f3f7ffd0cc8f3e
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1476t⟩
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tl.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476tr.values = true := by
  decide +kernel
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 1) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 744773437
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e33f7c3103c7cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 1) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 744773457
noncomputable def c1478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3333f7cfdf0cbffcf0c43fc00c3c303ff00f1
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1478t⟩
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 1) c1478t.values = true := by
  decide +kernel
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 744773477
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c3c3033f03fc
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e33f7cfdf0cbc3e
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 744773537
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4ffcfff3c3133f3cfc00c3c300fc03fc
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfe3ffbffdf0f4cfdf3f7c32
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 744773557
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff3c3133f3cfc00c3c300fc03fc
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33f8ffe3ff7ffd33f7cfd0ff7c32
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 744781217
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cccfe3ffbc323ff7ffd30fbcfdf0f4cfd03c4030f0c3c310fc43fd
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 744789217
noncomputable def c1483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3330f83fe3ff8cfdf3f7c3100c3c3003c7c32
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1483t⟩
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  decide +kernel
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 4584797217
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3d33f7cfdf0c40f100c3c3030c70f1
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff0cc0cf30f80fec3fb0cf
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 10984797217
noncomputable def c1485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303efc3f7f032fc0f4f3f1fcfc4f0fdfc3c400f13c3c4f031000c3f030fc0c433f1
noncomputable def c1485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cf0cf3cf3cf3c33ff0fefc0cff0cfffcf83f3e3fcfbf33e0ccf8f33e03cf8f0fe
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1485t⟩
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  decide +kernel
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  decide +kernel
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 16104797217
noncomputable def c1486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff30fbc330ffccfdf3f7c3100c3c3003c7c32
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1486t⟩
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 1) c1486t.values = true := by
  decide +kernel
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 17384797217
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfdf0c80f100c3c30f0c7c3d
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfef0cfcff
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 18664797217
noncomputable def c1488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcfff0c8cfdf3f7c3100c3c3003c4c3e
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1488t⟩
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  decide +kernel
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 23784797217
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f3f4ffdfff40f100c3c30f0c4cfd
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffffe30f83fe3ffbc33
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 1064693257
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0ccfc330f30c0cc33330cfcc33030c30c33f030000c0f03000c33c30c
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303efc0cff0323c337f0cd0c0fbc00d0c334c0f1003c700f1f03c730cd
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 1064773257
noncomputable def c1491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1ff303cc3f33c313330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c1491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffef0ccc3efff7c3233f83fdcff70fdf0f40fdf3f4ffd
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1491t⟩
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tl.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491tr.values = true := by
  decide +kernel
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 1064645337
noncomputable def c1492tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab6c691a3c01560000a04002c692b2c015748d24d0ab6a691a3c0001495a450ab28009a1c000000006000004ad2180015604d2450002a692b2c
noncomputable def c1492tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b5f48d232cab6c6927da594e000120d6d781348cb000a0001638002cad258e0001690ca04055d2566c92aca0000e08ab6a6927da
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x292b523402692b4a34926928d229a440048000), (unpackWindows 5 3 5 0x156d015655940028000), c1492t⟩
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  decide +kernel
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 1064653357
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c3103c4cf1c3c0ccc00c303003c3ccc
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ccc3ef0f8cfe3c37f0dffc7c0d0c37c32
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 1064661357
noncomputable def c1494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cff0dcc34f0df0c80f1c3c7ccc00c0cccf0c430d
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1494t⟩
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  decide +kernel
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 1064693357
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x59c3281015604d1c54ab8ce93a3401560000a040000003281000a9a3acb0002ce8eb2c000000006000003ace1802aca0026870ab8a693a34
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c5b49d26ecab8ce8e6da594e000120d71681349bb000a0001638002bace58e0157475a2e4055d2747452aca0000e08ab8a68e6da
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85813013) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x28eb527402693a4d349bace9d1c9a380048000), (unpackWindows 5 3 5 0x1571015655940028000), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 2) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85813013) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 1064701357
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd6d1c540004db47150000eb38a04000368e28100013a38a04055813471501560000a04002ba6da44000b474e910002b5ada4400000000600ab28009a1c000b36b69100000003281
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x163474db4c058a68e9db016336b5b4d65380004830162d6b5b4c058ba6d6d3000ae9d22e8002b5b48ba000b36d22e8ab2800038200014759c54002a68eb2d000a0001638002d1d68ba
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61294357) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa3ace9d26da35b40269474d3473a6d9b5ad6b40048000), (unpackWindows 4 3 5 0x15655940028000), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61294357) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 1064733357
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3230f8ffdfcf43fdfff433df0c40f1333003033c3cf0f330f3d
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 1064741357
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc33f0c8f3dfcf4c3ef3c40f133c7ccc00c0cccf0c433d
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 1064773357
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1268ca04002be4f92c01560000a0400000032812aca0026070002a60d92c00000000600000364d1800000f934600002b64f92c
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16538000483000a0001638002b64d58e000af935638055c9f27b5000106c9a5400049f2695015706c9ed4ab28000382
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22952478357) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24f941b20260f93db27be4d6c9a98340048000), (unpackWindows 4 3 5 0x15655940028000), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 2) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22952478357) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 1064781357
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3f40cfd0f3f430fd3ccf7f33d3c3f4f03d00fc40ff13c0c400303c333f0cc003c4333d
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0330cff83ffe0c3fbf0320c0f83cfe3fff40ffd0fff4f3fd00ff433fdfcff7fffd
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 1064789357
noncomputable def c1501t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333f3fbfcfe033fbf0320c0f83cfe3ccf400f10ccf7f0cc000c0f0cc3c0c7f33d
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1501t⟩
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 2) c1501t.values = true := by
  decide +kernel
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 1064645377
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cf8c3ef0f8f3ef3c40f133c7ccc00c0cccf0c7c32
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 3624645397
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f30fbc33cc3c0f1c3c7ccc00c0cccf0c7c32
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 8744645397
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x49c32810157074aae4abade1783401560000a040000003281000a983a4b0002de0e92c000000006000003a4e1802aca0026070abaa617834
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1570bc1d5c00041d27175d5a04c2eed756c2f0bbb2aeb7839b296538000483000a0001638002ba4e58e2aea9839b280558130717
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735110497154) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f0ba61783a50bc00983a4ebc1c98380048000), (unpackWindows 5 3 5 0x1575015655940028000), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 2) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735110497154) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 11304645397
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cbf0f2fccc400f1fc0cbf0310ccc7f0cc000c0f0cc3c0c4f331
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3ff033fc03c330f0f0f8fc3e3c0fbf03e030fbfc3e
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 16424645397
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ccc3ef0f833ff3c40f133c7ccc00c0cccf0c7c32
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 17704645397
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0fcc3ef0cc33f33c80f1f0cbccc00c0cccf0c7cf2
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 1064693437
noncomputable def c1508tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc0f3f0fcfc03ff03c3c3f0f0000c3f03003cc033f0
noncomputable def c1508tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f0ff3cffcf0f0fcfccf00f3cfc0f0333c3ccf03f3c
noncomputable def c1508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c1508tll c1508tlr
noncomputable def c1508trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf37f0cd0cf34f3cd3ffc7f00d003c40cf13cfc4f0cd
noncomputable def c1508trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cff0fefcffbfffefc0c8303e0ff34ffcdfff343f3e
noncomputable def c1508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1508trl c1508trr
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1508t⟩
theorem c1508tll_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tll.values = true := by
  decide +kernel
theorem c1508tlr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tlr.values = true := by
  decide +kernel
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c1508tll c1508tlr (by decide +kernel) c1508tll_closed c1508tlr_closed
theorem c1508trl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trl.values = true := by
  decide +kernel
theorem c1508trr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508trr.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1508trl c1508trr (by decide +kernel) c1508trl_closed c1508trr_closed
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 1064701437
noncomputable def c1509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b1d5bcc000a3656f30002c595bcc2df636322e0b7db2318b02df718c62c0b7dc58c8b82df6c6462c0b7d80038b02df601c62c0ab28009b9c00000000600b7d8000180596e0003690b7d8e318b0
noncomputable def c1509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc761c54002b18ec2d00011631c540000d8c71501563631c54055c58c7150000c638a0405580002810000000ca0405bc62cdd4016e38b375005bb22cdd4016ec63b7500003b0e281
noncomputable def c1509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562290132) c1509tll c1509tlr
noncomputable def c1509trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x165b8e3166d596ec6459b405b8e3166d596e01c59b565b800366d016e01c59b405bb19166d2acb18b1974ab2b22c65d000b18b1974ab28e2c65d2aca01b19740028e2c65d000ac8b197405b800366d
noncomputable def c1509trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16718b2acc059b18eae3016638b2acd6538000483016601b2acc059b22cab3000b16326e8002800058e000a36326e965bc63166d596ec8c59b405bc63166d2aca0000e08002b1d89ba
noncomputable def c1509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24614475373) c1509trl c1509trr
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671532637) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xc762318b2311c62c644038b18e8c58c8b0716458c1b1801b00018000), (unpackWindows 6 3 5 0x165b80b7015655940028000), c1509t⟩
theorem c1509tll_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tll.values = true := by
  decide +kernel
theorem c1509tlr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tlr.values = true := by
  decide +kernel
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562290132) c1509tll c1509tlr (by decide +kernel) c1509tll_closed c1509tlr_closed
theorem c1509trl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trl.values = true := by
  decide +kernel
theorem c1509trr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509trr.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24614475373) c1509trl c1509trr (by decide +kernel) c1509trl_closed c1509trr_closed
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671532637) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 1064709437
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c40f133c4cfc00c3c30f0f3cfc
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccf3efcfbc3ef337c3230f833e
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 1064773437
noncomputable def c1511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e33f7c3103c7cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1511t⟩
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  decide +kernel
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 1064781437
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f10fc4cfc00c3c30f0f3cfc
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfe3ffbffdf3f43fd3ff7c32
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 1064789437
noncomputable def c1513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333ffbffe30fbcfdf0c83fe03c7cfcf0c7c3c00c3c3033f0cfd
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1513t⟩
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  decide +kernel
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 1064781457
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c3100c0cfcf3f00f1
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ffbc320ff4ffdfff4c3e
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 1064653537
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff33fc3ff3cfcc3f0cfc0ff303c3fc3ff0f3c0030c0c0cf00fc00fc
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333f8ffe30fbfcdf0cbc3e0f37c0df337cf103c4cf10fc4fcd
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 1064661537
noncomputable def c1516tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff0ff000c03f0cfc3ff0
noncomputable def c1516tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc7c31fff0031c0c40f1
noncomputable def c1516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c1516tll c1516tlr
noncomputable def c1516trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdf3343cdcf340cd003700df0370cd
noncomputable def c1516trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff8cfe30cbc3230fbcfe
noncomputable def c1516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1516trl c1516trr
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1516t⟩
theorem c1516tll_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tll.values = true := by
  decide +kernel
theorem c1516tlr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tlr.values = true := by
  decide +kernel
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c1516tll c1516tlr (by decide +kernel) c1516tll_closed c1516tlr_closed
theorem c1516trl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516trl.values = true := by
  decide +kernel
theorem c1516trr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516trr.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1516trl c1516trr (by decide +kernel) c1516trl_closed c1516trr_closed
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 1064669537
noncomputable def c1517tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3fc3ff000c03f0cfc00fc
noncomputable def c1517tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1f0c40f13ff3ffc30c70f1
noncomputable def c1517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1517tll c1517tlr
noncomputable def c1517trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fbfcdc0cbc320f373cdf034ccdf334fcd
noncomputable def c1517trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccffefff8c33f3f83fe03fb0fe33fb3fe
noncomputable def c1517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1517trl c1517trr
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1517t⟩
theorem c1517tll_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tll.values = true := by
  decide +kernel
theorem c1517tlr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tlr.values = true := by
  decide +kernel
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1517tll c1517tlr (by decide +kernel) c1517tll_closed c1517tlr_closed
theorem c1517trl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517trl.values = true := by
  decide +kernel
theorem c1517trr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517trr.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1517trl c1517trr (by decide +kernel) c1517trl_closed c1517trr_closed
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 1064693537
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc0fff0f3fc033f033fcfcff03f3c3c3f00ff0000c003f00ccf3f0fc
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffefc0cc303e3ff37f0320cff8f0cd3f33400f1ffff0f03103fc4f3cd
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 1064701537
noncomputable def c1519tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa9bbf2b00005df97942aca0026e7005581377940000000060000056ef1800000fcbc60000032b7794
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1966a05400033502810001766a0540005de3281000b9656f3005580002810000000ca0400065e3281
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769219532) c1519tll c1519tlr
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x166fcb2bac059a6ecaeb01675bb2bac002e59a9c2000afcbd638002dd9a9c2594e000120c002a6ef58e2aca0000e08002800058e0156cadd8f4002d6ecd2d000afcb34b4055813763d015777e58f4002d6ef58e
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711904557) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1966aecd5df9656e04df2cadd957e5f5bbd377bf2cadd89bb00048000), (unpackWindows 4 3 5 0x15655940028000), c1519t⟩
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tll.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlr.values = true := by
  decide +kernel
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769219532) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711904557) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 1064709537
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7ff1f0c40f1f3c43fc3ff0cfc00c03f0f3f3ffc
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3333fbcfe3ffbc3e3cfbc32f337fcd30fbf3e
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 1064733537
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33f8ffef3f7ffd0fc7c3d33f7c32
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 1064741537
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c03f033f03fc
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ffbc32f0f7cfdfff4c3e
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 1064749537
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfe3ffbffe30fbc3ef3f7ffdf0c8cfe
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 1064773537
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c03f033f03fc
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ffbc32f0f7cfdfff4c3e
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 1064781537
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33f8ffe3ff7ffd33f7cfd0ff7c32
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 1064789537
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3f8ffefff8c3ef3f7ffdf0c8cfe
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 1064653557
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7c3103c4cf1c3f0cfc00c303003f3cfc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef0ccc3ef0f8cfe3f37fcdffc7c0d0f37c32
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 1064661557
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f1003403100c0cfcf3f3c31
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfc3230fbfcd0f373cd3f34c32
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 1064669557
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff130373f1c3c43f13fc7cfcf0c70fc00c00fc33f00f1
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cccfe03fb0fef3fb032f0c8fcd0f373cdff34c3e
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 1064693557
noncomputable def c1530tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8b62005aad005580002812ae36abaad0ab8baaeab48b62eabaad22d8daaeab42ae299baad0002a66eaac000aeabaab0ab2800999c000000006000003aae1808b6200266722d8a66eab4
noncomputable def c1530tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c5b57562e405582d58b9015757562e5716cdd58b96c5b37562e5716d5d58b96c5a04ce2e5b168000b255c5a04ce2e40004dd57150001570ca04055813371500015755c54055cdd58b9
noncomputable def c1530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1530tll c1530tlr
noncomputable def c1530trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6c5a0002364ab280003826c5a0b55d15b16d5d57455c5a0b55d1571680008d901575755d15716cdd57456c5b3755d15b1681337456c5a0b562e5716813374501573755d15716d5d5745
noncomputable def c1530trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x594e000120db1380004832ae20059b58ab8daae6d68b636ab9b5a2d880166d62ae2eab9b58ab8a66e6d68b6299b9b58002daae58e000a0001638002baae58e8b620025b3a2d8baae6d6
noncomputable def c1530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394578486146) c1530trl c1530trr
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586590734521) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb02d5abab3754099daae755c99b80048000), (unpackWindows 8 3 5 0x8b6255c5b16ae2d015655940028000), c1530t⟩
theorem c1530tll_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tll.values = true := by
  decide +kernel
theorem c1530tlr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tlr.values = true := by
  decide +kernel
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1530tll c1530tlr (by decide +kernel) c1530tll_closed c1530tlr_closed
theorem c1530trl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trl.values = true := by
  decide +kernel
theorem c1530trr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trr.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394578486146) c1530trl c1530trr (by decide +kernel) c1530trl_closed c1530trr_closed
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586590734521) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 1064709557
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcdf3343cdffc43f13fc7c0d33c7c3103c7cfc00c0cfc0ff3cf1
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff3fffbcfe3ffbc33fcf833e3cf8c3ef0c8332f0f8cfe
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 1064733557
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0ccffdfff7c32f0c40f100c0cfcf3f03fd
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 1064741557
noncomputable def c1533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33fff43fd3ff7c3233f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1533t⟩
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  decide +kernel
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 1064749557
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3330fbffdf0c8cfe0ff40f1f0f7cfc00c0cfcf0c4ffd
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 1064773557
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfe3ffbffdf3f43fd3ff7c32
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 1064781557
noncomputable def c1536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f43f1f0f7c3100c0cfcf3f00f1
noncomputable def c1536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfe3ffbc320ff4ffdfff4c3e
noncomputable def c1536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1536tl c1536tr
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1536t⟩
theorem c1536tl_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tl.values = true := by
  decide +kernel
theorem c1536tr_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536tr.values = true := by
  decide +kernel
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1536tl c1536tr (by decide +kernel) c1536tl_closed c1536tr_closed
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 1064789557
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0333fffbfffe03ffbf0320c0f83ffe3cff400f10cff7f0fc000c0f0fc3c0c7f3fd
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 2) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 1064661577
noncomputable def c1538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1c03403100c0cfcf3f3c31
noncomputable def c1538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff83fe30cbc3230fb3fe
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1538t⟩
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tl.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538tr.values = true := by
  decide +kernel
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 1) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 1064669577
noncomputable def c1539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f1c3c4c3100c0cfcf3f3c31
noncomputable def c1539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefff83fef0cb03e30fb3fe
noncomputable def c1539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1539tl c1539tr
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1539t⟩
theorem c1539tl_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tl.values = true := by
  decide +kernel
theorem c1539tr_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539tr.values = true := by
  decide +kernel
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1539tl c1539tr (by decide +kernel) c1539tl_closed c1539tr_closed
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 1064701577
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xab8800965d00015ab311400062acc45000a96630b400055982810000cc61c54055812cc450000000ca04002b315bcc01560000a04002d6b5bcc00000000600ab28009b9c000b8ad6f30000630e281
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x59a598ae301678ad6acc059b315ab3594e000120c002d6ac9e2000b8ab2788059d6b5ab300018ade258055813789600015ade258ab2800038200238ad5974008b31565d000a0001638002b3189ba
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2372621917) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x198c2598662b8ad6b5ae2acad5804b00048000), (unpackWindows 4 3 5 0x15655940028000), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 2) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2372621917) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 1064709577
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd33c7cf13337c3100c0cfcf3f00f1
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8f3e30fbc3e0cfbf3e
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 1064733577
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4cfc00c3c30f0f3cfc
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccffefffbcfef0c8c3e33f83fe
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 1064741577
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ffbc3230f8ffe33f40f1f0f7cfc00c0cfcf0c7cfd
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 1064749577
noncomputable def c1544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc330ff8c3ef0f8ffef3f40f133f7cfc00c0cfcf0c7c32
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  decide +kernel
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 1064781577
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfcf3f00f1
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330ff8ffefff8c3e3ff7ffdf0c8cfe
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 1064789577
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fef0c8c3e3ff80f133f7cfc00c0cfcf0c7cfd
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 15144645597
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcc3ef0cc3fff0c40f100c0cfcf3f3c32
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 18984645597
noncomputable def c1548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff30f80f1f0cbcfc00c0cfcf0c7c33
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1548t⟩
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  decide +kernel
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 1128653537
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c40f10ff00fcc3f33fcffc03f03fc0cf000c3030f3c303c
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc33f0fbc3230f8cfe3f37ccd0f37c0df3c43f13337fcd
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 1128653597
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf034ccdf3c40f133c43f1cff30fc0ff303c00c303003f3c31
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff3f3cfc3333cc3f333f8c3ef0fbfcd0f34fcdf0c8ffe
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 21608677217
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccd0fc4cf1f3c7c0df0c4ff0ffc3cf000c0cf00fc00f1
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ffc33c0ff0ff3ffbc3e33fbc323f37fcd30fb033
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 1128693237
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4cf13c33f0cf0c4c0cf0300f000c3030c3c030c
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3330fbc3e33f8ccdf337ff10fc4ff1f037c32
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 1128693257
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cfccdc3c4ccdf0cbf0cf0c730c00c030c3c300f1
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 1128693297
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff103c4cf1f3c4f0cfc33c0c00c0c0c0c33c31
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3f3fb033f0ccc3ef0fbccdf034ccdf0c8cfe
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 1128693337
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432812aca0026874055d23493401560000a0400000032810001495a450002a692b2c000000006000004ad2180015604d2450002c692b2c
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b5f48d232cab6c6927da594e000120d6d781348cb000a0001638002cad258e2adb1a468f4055d2566c92aca0000e08ab6a6927da
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736224680509) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x292b523402692b4a34926928d229a440048000), (unpackWindows 5 3 5 0x156d015655940028000), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736224680509) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 1128693357
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa993a8b4002c9d193500011938a040003a8e2812aca002647400049d471401560000a040003a32714000000006000558132714000118c9c500000003281
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x56c6318cb015a993a34d6538000483015b274632c056ba318cb000ae8c9ae8002c6326ba000b18c64d4ab28000382000a0001638002c9d46ba
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732109109) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24ea4632746404ca318ba3193a299380048000), (unpackWindows 4 3 5 0x15655940028000), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732109109) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 1128693437
noncomputable def c1557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc0f3f0fcfc03ff03c3c3f0f0000c3f03003cc033f0
noncomputable def c1557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c43f3c3fcf3ff3c3ccf3f33c3c0f3f03c0ccf00f3c
noncomputable def c1557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1557tll c1557tlr
noncomputable def c1557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3433cd3cf37f3cdfc034f0cd033c4f3f13ffc7f0cd
noncomputable def c1557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f033fc3fbf3feffff8303e3ff37ffcdfc0c83f3e
noncomputable def c1557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c1557trl c1557trr
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1557t⟩
theorem c1557tll_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tll.values = true := by
  decide +kernel
theorem c1557tlr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tlr.values = true := by
  decide +kernel
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1557tll c1557tlr (by decide +kernel) c1557tll_closed c1557tlr_closed
theorem c1557trl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trl.values = true := by
  decide +kernel
theorem c1557trr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trr.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c1557trl c1557trr (by decide +kernel) c1557trl_closed c1557trr_closed
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 1128693457
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc33f0c8ccdf334c3e33c7c3103c4f3c00c033cfcf3cf1
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 1128693497
noncomputable def c1559tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf3f33c03cf03f3cfc0f0333c000c00f303c0f0f33c
noncomputable def c1559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cdfc034f0cdfc334f3f13c0c400f1033c4fff1
noncomputable def c1559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c1559tll c1559tlr
noncomputable def c1559trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff8303e0fcfbf0fe3ff37ffcdfcf340fcd0ff37f032
noncomputable def c1559trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3fcfcc3ff33ffcc33f3fc0ccf0f3fc3ccf3f3
noncomputable def c1559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c1559trl c1559trr
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1559t⟩
theorem c1559tll_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tll.values = true := by
  decide +kernel
theorem c1559tlr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tlr.values = true := by
  decide +kernel
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c1559tll c1559tlr (by decide +kernel) c1559tll_closed c1559tlr_closed
theorem c1559trl_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559trl.values = true := by
  decide +kernel
theorem c1559trr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559trr.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c1559trl c1559trr (by decide +kernel) c1559trl_closed c1559trr_closed
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 2) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 1128693537
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff0f3fcfcff003fc3f3f3fcfc0cff00cfcfccf03f3c0ccf0003000fc00ff03ccf03cfc
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0330cff83ffefc0c8f3cd3ff34303efc3340ff13c334f0313fff3fffc003c4fccd
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 2) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 1128693557
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf13f3c4f0f1fc0c400f1fc3c4f33cfccf0033c000c003300ccf0f031
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccfbf0330c0fbf03e0ccf8fccdff3340ccd3c337f0cd0f337f032
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 2) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 1128701217
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa99328b4002c99193d000118c985400049946152aca0026474000328c281015604c9854000000328100000000600055800028100011930a040003232615
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57c6318cb015e993234d6538000483015f264632c057b2318cb000ac8c9ec8002c6327b2000b18c64f4ab28000382000a0001638002c9947b2
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723720509) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x24ca4632646404ca318b231932299300048000), (unpackWindows 4 3 5 0x15655940028000), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723720509) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 1128709217
noncomputable def c1563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbc330cf8c3ef0f8f3ef337cf133340f100c3c3133c7c32
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  decide +kernel
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 2408717217
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc7c0df3c43f13fc7c3103c40f000c3030c3c0cf1
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303fc0f0c3ccfef3f8c3ef337c32f0fbc33
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 15208717217
noncomputable def c1565tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3f3f00ffc0fff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c1565tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf37f0cd0cf34f3cd3ffc7f00d003c40cf13cfc4f0cd
noncomputable def c1565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c1565tll c1565tlr
noncomputable def c1565trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cff0fefcffbfffefc0c8303e0ff34ffcdfff343f3e
noncomputable def c1565trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3f03cfc3f3f3fcfcf33f3c0fff03f0ccfff33f
noncomputable def c1565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1565trl c1565trr
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c1565t⟩
theorem c1565tll_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tll.values = true := by
  decide +kernel
theorem c1565tlr_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tlr.values = true := by
  decide +kernel
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c1565tll c1565tlr (by decide +kernel) c1565tll_closed c1565tlr_closed
theorem c1565trl_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565trl.values = true := by
  decide +kernel
theorem c1565trr_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565trr.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1565trl c1565trr (by decide +kernel) c1565trl_closed c1565trr_closed
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 1128733537
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33f8ffef3f7ffd0fc7c3d33f7c32
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 1128773237
noncomputable def c1567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3230f8cfd03c70f1f3f7fcccf30fccc33003000300cc0f33c31
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  decide +kernel
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 1128773257
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c43f1ff303cc3f33c313330ff0ffc3cf000c0cf00fc3ccc
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbc3330fbffdf0c8cfecff7cfd0ff70fdf0f40fd33f4ffd
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 1128773277
noncomputable def c1569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7fcc30c7c310f333cc00c00ccc330fcc
noncomputable def c1569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f80fec3fbc3230f4cfdf3f403e
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1569t⟩
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tl.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569tr.values = true := by
  decide +kernel
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 1128773337
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a432812aca0026a74055d63593401560000a0400000032810001595a450002a6b2b2c000000006000004ad2180015604d6450002c6b2b2c
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b5f58d632cab6c6b27da594e000120d6d781358cb000a0001638002cad258e2adb1ac6af4055d6566c92aca0000e08ab6a6b27da
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736224811709) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b2b5635026b2b4a35926b28d629ac40048000), (unpackWindows 5 3 5 0x156d015655940028000), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 2) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736224811709) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 1128773377
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f7ff1f0f43f133c7cf13fc7c313f33fccf3300300fc0ccc0f300f1
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcfc3333ccffe33fbcfefff8f3ef0f833e0cc83fdfff7c3230fbf3e
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 1128773437
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3e33f7c3103c7cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 1128773457
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0cccfdf3f7c32fff3c3100c03fc3ff00f1
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 1128773477
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcf0c43fc00c0cfcf3f0ffc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3f8c3e33f7cfdf0cbc3e
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 1128773537
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c03f033f03fc
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f8cfe3ffbffdf0f4cfdf3f7c32
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 1128773557
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc3e33f8ffe3ff7ffd33f7cfd0ff7c32
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part176
