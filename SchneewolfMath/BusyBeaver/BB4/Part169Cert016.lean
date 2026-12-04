import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c789M : Machine 4 := unpackMachine4 1035189397
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc2c0f08c00200ff70002c030800cc003c40cf0000c030f00f3c003f1
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333ccc0333300cc303330ccccf0e0c338300ec3f08c00e30c383cce
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 1035197397
noncomputable def c790tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab91ddf324000337789500011dde25400039232815733ba6eea000000032810001148ca055ccde3bba8000b78eeea15c95e3bba80000036dc5000000001800001b7246000005e29180000bb66eea15c96e9bba8
noncomputable def c790tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x551b6ee26000bb725438002de2950e01540000c0a4ae53778e5cab94dde394002800050ecab91dde394aae47778e592b91dde3964ae5377cc9cab91ddf324aae5377cc9cab94ddf324aae53778e5
noncomputable def c790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520683871433) c790tll c790tlr
noncomputable def c790trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x573378ed5795c96d9b55e572578ed57a4ae00dba5292b94dde51b2ae5377946cab8036e94b2ae47779462ab91dde51a4ae477794692b8cdde51a4ae00dba322ab8036d8e8aae3377946cab8cdde518aae5377946
noncomputable def c790trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x39951b74df3e655bbc77cf9251b74df30155bbc77cc0028006dab01546db37cf9256ef1df300006db920f9251b74e6ee6546dd39bb9256ef1e6e5733ba6d57b9251b6ce6ee655bbc79b80006ef1483
noncomputable def c790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497180517726) c790trl c790trr
noncomputable def c790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22933347878) c790tl c790tr
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1ba6ef1ded9b01b74dde3bbb37736e9bbc4db71b6cbc53b7240030000), (unpackWindows 10 3 5 0x32ae495c2ab8ae655c9732ae49402a80028000), c790t⟩
theorem c790tll_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tll.values = true := by
  decide +kernel
theorem c790tlr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tlr.values = true := by
  decide +kernel
theorem c790tl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520683871433) c790tll c790tlr (by decide +kernel) c790tll_closed c790tlr_closed
theorem c790trl_closed : every (GhostNGram.checkLocal c790M c790S 2) c790trl.values = true := by
  decide +kernel
theorem c790trr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790trr.values = true := by
  decide +kernel
theorem c790tr_closed : every (GhostNGram.checkLocal c790M c790S 2) c790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497180517726) c790trl c790trr (by decide +kernel) c790trl_closed c790trr_closed
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 2) c790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22933347878) c790tl c790tr (by decide +kernel) c790tl_closed c790tr_closed
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 1035109437
noncomputable def c791tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000fc033c03cf00c0f0ff30003c0fc30000c0f0303ccc030f0
noncomputable def c791tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30203c0b0c023300b030200f37000200fc430cd0f334c002
noncomputable def c791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c791tll c791tlr
noncomputable def c791trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e00c38c00e0c038cc0e0330b0cc233c0800c2c030b03c2
noncomputable def c791trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33333ccccc330f0cc0333300cc303333c3830ce0f3380c33
noncomputable def c791tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c791trl c791trr
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c791t⟩
theorem c791tll_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tll.values = true := by
  decide +kernel
theorem c791tlr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tlr.values = true := by
  decide +kernel
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c791tll c791tlr (by decide +kernel) c791tll_closed c791tlr_closed
theorem c791trl_closed : every (GhostNGram.checkLocal c791M c791S 2) c791trl.values = true := by
  decide +kernel
theorem c791trr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791trr.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 2) c791tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c791trl c791trr (by decide +kernel) c791trl_closed c791trr_closed
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 2) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 1035189437
noncomputable def c792tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f03cf00c0f030f0000c0f030003c00cf0
noncomputable def c792tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f08c00200f08000200fc430fd00ff70002
noncomputable def c792tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c792tll c792tlr
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ccc303303ccc00330f33803ce300cc30ce33c3800ce0c03b0fc200038c00e03c380cce
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c792t⟩
theorem c792tll_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tll.values = true := by
  decide +kernel
theorem c792tlr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tlr.values = true := by
  decide +kernel
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c792tll c792tlr (by decide +kernel) c792tll_closed c792tlr_closed
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 2) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 2) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 1035053457
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f038c33c008c0df034c0e33c7cfc03c40fc00c303033f3cf1
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 1035109457
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc020300b0c02c000803cd00008c0020c03400f100fc430f0000c000f0003f03c0d
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330cc3c330c0cc0033300cc0c330f038300e33038000ec3c08cf023003830ce
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 1035157457
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfc3dc008c0ef3f00f100c00fc33f0c3d
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 1035189457
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3000b03c200008303d00ff70002003c43cf0003f030f0000c000f0033c003f1
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333cccc0330f33800330c0cccf0e00338c00ec3f08000e0c03830ce
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 2) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 2) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 1035045477
noncomputable def c797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038c3303c403003f3002
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  decide +kernel
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 2315045497
noncomputable def c798t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff0ccc0ff03b0023038c3333c7cfc03c40fc00c303033f3cf1
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c798t⟩
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  decide +kernel
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 3595045497
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc03cc0f30ccc02303800fc3c703103c70fc00c00fc00c7002
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 4875045497
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f3038c3303c403003f3002
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 8715045497
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc0e30cc0f100c003c03f3002
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 16395045497
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fcc33f008c0ef0cfc3103c4cfc00c00fcf3f3002
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 17675045497
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc0e30cf00200c00fc03c7c02
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 18955045497
noncomputable def c804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc0e30cfc33f3f00f100c00fc33f3002
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  decide +kernel
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 21515045497
noncomputable def c805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f3038c3303c403003f3002
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  decide +kernel
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 1035109537
noncomputable def c806tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1540b772c0000000328101770b772a0002e6ddca801779b772a000000dd79401760b772a00001baf1800000000060000040c918000019a74600002c2ddca8
noncomputable def c806tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb9a754380007730916000a0001438002c0c950e000a6ebd438002dbb986d01540000c080005bb98150001d78ca0400053a3281000b6ee76a40007730302
noncomputable def c806tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 26358401) c806tll c806tlr
noncomputable def c806trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1779b75598aa60006f76dabd6ee6d6805d82dd56601770b75598aaf5bb9b52dabc0002d6805500dd63e2abddcc2c680556606f2600256ee690b6af7730b5a
noncomputable def c806trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x155dcdbbecbb57736efb2a98005bbec0556616efb2ed5985bbec0028006eab0001dcd3b2cbb57736f762ed4005bdd8bb56616f760001981920cbb50016efb
noncomputable def c806tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22942011254) c806trl c806trr
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1429955676954) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xcdbb0b7416ee69d01bb6ee7b9b6616002ddcd3b981baf819398180030000), (unpackWindows 6 3 5 0x5d954c2ed402a80028000), c806t⟩
theorem c806tll_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tll.values = true := by
  decide +kernel
theorem c806tlr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tlr.values = true := by
  decide +kernel
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 26358401) c806tll c806tlr (by decide +kernel) c806tll_closed c806tlr_closed
theorem c806trl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trl.values = true := by
  decide +kernel
theorem c806trr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806trr.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22942011254) c806trl c806trr (by decide +kernel) c806trl_closed c806trr_closed
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1429955676954) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 1035189537
noncomputable def c807tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1c243140400000000c5010000062431404049b4567d92801251159f64a0015b4567d92800528059f64c0049b0167d92801250059f64a0015b0167d9280000067cf0c000000000003000000111890c00000045c2430000000019f3c5000054567d928
noncomputable def c807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14a6511a02628c800000586852a07d94561a0001467cf2838000544624a0e000151709283800007d94521600001f6511808001259f6516d0052800001808001259f65b510000167d94454000559f65b290001567d945b4000500000a0e
noncomputable def c807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2096153857) c807tll c807tlr
noncomputable def c807trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x49428001681f852a07d94567214a30000681f8015b4567ca660126c059f299804944567ca660126d159f299804940167ca6650a81f6515969b2a07d94565a50a8000005968014a0067cc3e0004967d9511800007d945c4a6ca8000005968015b0167ca66
noncomputable def c807trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x126ca65159f834942994567e0c56ca65159f8314a3000167e0c56ca00059f8349b2800167e0c014a65159f830001400067cac00006511890300001945c240c56ca6515a07e49b28001681f9250a6515a07e49b29945681f9250a00059f83
noncomputable def c807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95425583751294) c807trl c807trr
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1419035222054) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x4567c059f0067d945c59f65945600059f65119f3d1709446259446000180000), (unpackWindows 11 3 6 0x49b0056c049400048528c49b2856ca49428014a000140000), c807t⟩
theorem c807tll_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tll.values = true := by
  decide +kernel
theorem c807tlr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tlr.values = true := by
  decide +kernel
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2096153857) c807tll c807tlr (by decide +kernel) c807tll_closed c807tlr_closed
theorem c807trl_closed : every (GhostNGram.checkLocal c807M c807S 2) c807trl.values = true := by
  decide +kernel
theorem c807trr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807trr.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 2) c807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95425583751294) c807trl c807trr (by decide +kernel) c807trl_closed c807trr_closed
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1419035222054) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 1035109557
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330080f02c0008c002c300800f100fc430f0000c000f0003f003cd
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc330f0ccc0330c0cc0c33330383c0e33c08c00e0c03830ce
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 1035117557
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000803f100f3700020f3c000fc000c030f0033c000f1
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33300cc303303ccc30ce30038300e33c383cce
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 1035189557
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc002c0f0803f100ff700020f3c000fc000c030f0033c000f1
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc0330c0cc0f3333c3830cec3f08c00e0c0383cce
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 1035197557
noncomputable def c811tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11dde25400053778950001148ca04002829bbb00000000ca040001b6f28157240a6eea15c95e3bba8573378eeea000000db794000000006000005e29180000b78eeea15cc829bba8
noncomputable def c811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x550000302000a000143a4ae53778e5cab91dde394aae53778e5cab94dde3972ae5377cc92ab91dde394aae5377cc992b91ddf3272ae4777cc992b94ddf3264ae47778e5
noncomputable def c811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733977476297) c811tll c811tlr
noncomputable def c811trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x573378ed5795c9029b55ecab8000294b2ae537794692b800029495c95e3b55e2ab94dde51a4ae4777946cab91dde51800280db63e2b3800028680556ef1e262ab91dde51a4ae5377946
noncomputable def c811trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39950014df3015800537cf9956ef1df30155bbc77cf9256ef1df3e49400537cf9950014e6e0001bbc520f9956ef1e6e0158001b9bb9256ef1e6ee49400539b80028006dab
noncomputable def c811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498006795614) c811trl c811trr
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769824014) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x14dde3b01b74dde3bb8014dde378a40030000), (unpackWindows 11 3 5 0x195724ae155c5732ae48056732ae49402a80028000), c811t⟩
theorem c811tll_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tll.values = true := by
  decide +kernel
theorem c811tlr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tlr.values = true := by
  decide +kernel
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733977476297) c811tll c811tlr (by decide +kernel) c811tll_closed c811tlr_closed
theorem c811trl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trl.values = true := by
  decide +kernel
theorem c811trr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811trr.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498006795614) c811trl c811trr (by decide +kernel) c811trl_closed c811trr_closed
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769824014) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 1035053577
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300023000800f100fc403cd0f3c000fc000c030f0033c00cfc
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc0330c0cc0f3333c3830cec0f08c00e0c0383cce
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 1035069577
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0b03c2c000803cd00008c002003c43cf0003f030f0000c000f0033c003f1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333cccc0330f33800330c0cc00ce0c3380f0e30038300e33c380cce
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 1035093577
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300023000803f1003c40cf100f343cf0003f030f0000c00f30033c00cfc
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf330fccc30330f338c03303ccccf0e0fc38c00ec0f08c3c20c03830ce
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 1035109577
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c080f02c3c0b0c02c0008c0023300803f1003f000f1033c00030003c030f00f3c003cd
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf330f0cc0f33030ccc0330c0cccc330c3383c0e33c38300ec0f08c00e330383cce
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 1035117577
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000803f100f3700020f3c000fc000c030f0033c000f1
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc0330c0cc0f3333c3830cec0f08c00e0c0383cce
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 1035133577
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c2c0008c00200ff400f100fc400020c3f03cf0003f030f0000c000f0033c03cfc
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf330c0cc0f33000cc3cce00f38c0330c338cf0e00338300e00038c00e03c380cce
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 1035149577
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000803f100ff700020f3c000fc000c030f0033c000f1
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cccc0330c0cc0f3333c3830cec0f08c00e0c0383cce
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 2) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 2) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 1035173577
noncomputable def c819tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aaefabeaa0aa83eafaa882a0fabeaa2ea83eafaa800019abc60000000d96940000000060000034c91800000fabc600002beafaa8
noncomputable def c819tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa0d966aa20abe6afaa8baaf9abeaa0002b659aa882a19abeaa2ea866afaa8baaefabeaa0002e6afaa82aa19abeaa0aabe6afaa8
noncomputable def c819tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245125667496) c819tlll c819tllr
noncomputable def c819tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15557d6f0400055e3281000157d5e540004b35795baaed966aa00000003281baa0d966aa0aabb659aa882aed966aa00001923281
noncomputable def c819tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15054b357dd541557d5f7557555f57dd01552cd5f755754b35bc155d557d6f040554b35bc154152cd6f0405555f57dd
noncomputable def c819tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444541324225) c819tlrl c819tlrr
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244177402536) c819tll c819tlr
noncomputable def c819trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x541557d60f8aad1b2d91a0155969b49805555f583e000ad325438002beaf50e01540000c080001b2d302000a0001438002e6af50e
noncomputable def c819trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaabbeaf5562aa0fabd55a0a83eaf556baa0fabd55a0ad1b2d94a01552cd60f95054b3583e55d52cd60faead1b2d94a
noncomputable def c819trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474606094398) c819trll c819trlr
noncomputable def c819trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaa0d96555aeabe6af5562aa0d96555a0a83659556baa19abd558aabe6af556baaefabd558aa866af55682a19abd55a0abe6af556
noncomputable def c819trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x157565b2ceb000a001b2ac05565b2ceb541596cb3ad57565b2d6682aed96555aeabb659556541596cb59800065a6483
noncomputable def c819trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733288437078) c819trrl c819trrr
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245125666134) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474594822109) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6cb2036659ad5f5cb659abdf579b2d699396980030000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c819t⟩
theorem c819tlll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlll.values = true := by
  decide +kernel
theorem c819tllr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tllr.values = true := by
  decide +kernel
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245125667496) c819tlll c819tllr (by decide +kernel) c819tlll_closed c819tllr_closed
theorem c819tlrl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlrl.values = true := by
  decide +kernel
theorem c819tlrr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlrr.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444541324225) c819tlrl c819tlrr (by decide +kernel) c819tlrl_closed c819tlrr_closed
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244177402536) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trll_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trll.values = true := by
  decide +kernel
theorem c819trlr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trlr.values = true := by
  decide +kernel
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474606094398) c819trll c819trlr (by decide +kernel) c819trll_closed c819trlr_closed
theorem c819trrl_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trrl.values = true := by
  decide +kernel
theorem c819trrr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trrr.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733288437078) c819trrl c819trrr (by decide +kernel) c819trrl_closed c819trrr_closed
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 2) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245125666134) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 2) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474594822109) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
