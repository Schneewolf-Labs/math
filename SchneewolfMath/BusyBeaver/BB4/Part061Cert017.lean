import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def c2079M : Machine 4 := unpackMachine4 1115893247
noncomputable def c2079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f323334fcd00c80f10fc430c000030000c40cd
noncomputable def c2079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffcfc333ccff333338fce303830e3c38c33
noncomputable def c2079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2079tl c2079tr
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2079t⟩
theorem c2079tl_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tl.values = true := by
  decide +kernel
theorem c2079tr_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079tr.values = true := by
  decide +kernel
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2079tl c2079tr (by decide +kernel) c2079tl_closed c2079tr_closed
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 1125493247
noncomputable def c2080t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0ccc0d3334c320c300310003c0000300f1
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2080t⟩
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  decide +kernel
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 1128693247
noncomputable def c2081t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc3230fbccdc3c4ccd30cbc3100c70313c300000c3330cfc300f1
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2081t⟩
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 1) c2081t.values = true := by
  decide +kernel
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 1131893247
noncomputable def c2082t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33f0c8c3ef3370f13334c32c0c7f0c00c730c000030c3c300f1
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2082t⟩
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 1) c2082t.values = true := by
  decide +kernel
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 1135093247
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3230f80f1000030c00c4ccd
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 1141493247
noncomputable def c2084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccccd30c8c3e00c40f1000030c033000d
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2084t⟩
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  decide +kernel
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 1144693247
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340cd33343cd00c40f100003000c303f1
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccfe3cc8c3e3cf8ffe
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 1) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 2370293267
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31fc30031c0c730c00030000c30f0c
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0f2f0cfc323337ccd30c80f2
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 1) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 3650293267
noncomputable def c2087t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3203cbc3300c7031000030ccc30ccd
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2087t⟩
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 1) c2087t.values = true := by
  decide +kernel
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 4930293267
noncomputable def c2088tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x628c28103a299d31600e8ce74c5800000008a040005314638000000004000000134714000189d1c500e88134c58
noncomputable def c2088tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x746c0000e080072698a45001d3a62915d1b4e73a2d000a00268b5d1b0133a2d746c99ce8b4002d313a2d
noncomputable def c2088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000112622109) c2088tll c2088tlr
noncomputable def c2088trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x156000120dd1b4e745e28d8e000120dd1b01345e2000b4c516c800700098d2001d4c4e349d1b26745e2
noncomputable def c2088trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1573a6274e365ce739d301569a6274e36581339d303a29a62d3c0e8ce98b4f8d96002674e365a6739d3
noncomputable def c2088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62411246375) c2088trl c2088trr
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9d309a6298a4e744ce804d2989ce734ce604cc0048000), (unpackWindows 5 3 5 0x3a3603a200380028000), c2088t⟩
theorem c2088tll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tll.values = true := by
  decide +kernel
theorem c2088tlr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlr.values = true := by
  decide +kernel
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000112622109) c2088tll c2088tlr (by decide +kernel) c2088tll_closed c2088tlr_closed
theorem c2088trl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trl.values = true := by
  decide +kernel
theorem c2088trr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trr.values = true := by
  decide +kernel
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62411246375) c2088trl c2088trr (by decide +kernel) c2088trl_closed c2088trr_closed
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 15170293267
noncomputable def c2089tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4957cd5da4911255f00969c3400000d5da49100000009692140000000000801255f000002007157c00000801255f00001c34
noncomputable def c2089tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x49a35a398157d200d68e6055f70035a398157d268e8185455f4800a0615157dc0028185400049a3a06150001200d68e60
noncomputable def c2089tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 77312038996) c2089tlll c2089tllr
noncomputable def c2089tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x55f45a35768b557d100d5da2d00045a35768b4000500025a2d4957c025a39c000000000850155f7000096874001100d5da2d
noncomputable def c2089tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1254000281f5f49825a35a554957cd68e45c5f71800035a554957cd68e4524049800035a557d260000d6954049825a35a55
noncomputable def c2089tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 899912009) c2089tlrl c2089tlrr
noncomputable def c2089tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 378036190350944) c2089tll c2089tlr
noncomputable def c2089trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x45a35a2ce8001100d68b3a55f44035a2ce957dc000007027dc54000281f4049525a3a07d7d254968e81f4000500000b0a
noncomputable def c2089trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7d2600002560957d268d5d56a012600002560957d200d5d56a00048000955a957dc0002556a00048035755a8001268d5d56a
noncomputable def c2089trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 378031895382842) c2089trll c2089trlr
noncomputable def c2089trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7dc5400007c9dc61500000d0b0125400007c9c014b0000090301260968e5609f49825a395827dc1c0000240d261500000d0b
noncomputable def c2089trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7d12c968d5dadf44b0003576b0112c968d5dadf49525a35f5f01254000d7d7df49500035f5f01254968d7d7c044b0003576b
noncomputable def c2089trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 323346622745915) c2089trrl c2089trrr
noncomputable def c2089tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 553157428024706) c2089trl c2089trr
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 550395764056189) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x1a35a00d68025a68d5c035725a38968d000340009000080000), (unpackWindows 14 3 6 0x4957d57dc7dc61f49801261f7157d254049555f48001255f440011000140000), c2089t⟩
theorem c2089tlll_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlll.values = true := by
  decide +kernel
theorem c2089tllr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tllr.values = true := by
  decide +kernel
theorem c2089tll_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 77312038996) c2089tlll c2089tllr (by decide +kernel) c2089tlll_closed c2089tllr_closed
theorem c2089tlrl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlrl.values = true := by
  decide +kernel
theorem c2089tlrr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlrr.values = true := by
  decide +kernel
theorem c2089tlr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 899912009) c2089tlrl c2089tlrr (by decide +kernel) c2089tlrl_closed c2089tlrr_closed
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 378036190350944) c2089tll c2089tlr (by decide +kernel) c2089tll_closed c2089tlr_closed
theorem c2089trll_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trll.values = true := by
  decide +kernel
theorem c2089trlr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trlr.values = true := by
  decide +kernel
theorem c2089trl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 378031895382842) c2089trll c2089trlr (by decide +kernel) c2089trll_closed c2089trlr_closed
theorem c2089trrl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trrl.values = true := by
  decide +kernel
theorem c2089trrr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trrr.values = true := by
  decide +kernel
theorem c2089trr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 323346622745915) c2089trrl c2089trrr (by decide +kernel) c2089trrl_closed c2089trrr_closed
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 553157428024706) c2089trl c2089trr (by decide +kernel) c2089trl_closed c2089trr_closed
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 550395764056189) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 16450293267
noncomputable def c2090t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0f2f0cfc32f334c3203cbc3100c70313c300000c3330cfc30ccd
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2090t⟩
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 1) c2090t.values = true := by
  decide +kernel
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 17730293267
noncomputable def c2091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3cbc33f0cbccd30c80f2c0c7f0c00c730c000030c3c30ccd
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2091t⟩
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 1) c2091t.values = true := by
  decide +kernel
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 1093493287
noncomputable def c2092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f1f0c703130c40f1fc3330c3c3300c00030000c30031
noncomputable def c2092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3cc033333bccef0ccc32f0c8ccd3fc7ff1f334c0e
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2092t⟩
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tl.values = true := by
  decide +kernel
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092tr.values = true := by
  decide +kernel
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 1) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 1096693287
noncomputable def c2093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0f33334c3233383f1003430c0000c0000c700d
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2093t⟩
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 1) c2093t.values = true := by
  decide +kernel
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 1099893287
noncomputable def c2094tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c30c00c33030c30c30c300000000300c0c03c300
noncomputable def c2094tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4ff0cffc303f0cc3c30cf0cf3c333f0c
noncomputable def c2094tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c2094tlll c2094tllr
noncomputable def c2094tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1cf0c4fc31ff0c7cc31030c70c31330c43c31
noncomputable def c2094tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc7cff10ffc70ff130fc7c3f103fc4cff1
noncomputable def c2094tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c2094tlrl c2094tlrr
noncomputable def c2094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c2094tll c2094tlr
noncomputable def c2094trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cd0cf3733cd3cf3430cdfffc400cdc033730cd
noncomputable def c2094trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003bf332c003b3332c00c830320ccc8f332
noncomputable def c2094trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c2094trll c2094trlr
noncomputable def c2094trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccf3cefcf3833cef033830cecc33b33ce
noncomputable def c2094trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fcf03f330fcff0f3003cf00f33c3cc03f3
noncomputable def c2094trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2094trrl c2094trrr
noncomputable def c2094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2094trl c2094trr
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2094t⟩
theorem c2094tlll_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tlll.values = true := by
  decide +kernel
theorem c2094tllr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tllr.values = true := by
  decide +kernel
theorem c2094tll_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c2094tlll c2094tllr (by decide +kernel) c2094tlll_closed c2094tllr_closed
theorem c2094tlrl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tlrl.values = true := by
  decide +kernel
theorem c2094tlrr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tlrr.values = true := by
  decide +kernel
theorem c2094tlr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c2094tlrl c2094tlrr (by decide +kernel) c2094tlrl_closed c2094tlrr_closed
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c2094tll c2094tlr (by decide +kernel) c2094tll_closed c2094tlr_closed
theorem c2094trll_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trll.values = true := by
  decide +kernel
theorem c2094trlr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trlr.values = true := by
  decide +kernel
theorem c2094trl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c2094trll c2094trlr (by decide +kernel) c2094trll_closed c2094trlr_closed
theorem c2094trrl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trrl.values = true := by
  decide +kernel
theorem c2094trrr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trrr.values = true := by
  decide +kernel
theorem c2094trr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2094trrl c2094trrr (by decide +kernel) c2094trrl_closed c2094trrr_closed
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2094trl c2094trr (by decide +kernel) c2094trl_closed c2094trr_closed
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 1109493287
noncomputable def c2095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf330c8ccef0cc3f1000030c00c4ccd
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2095t⟩
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  decide +kernel
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 1112693287
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccd3f343f1000030c00c430d
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf30fcff333338fcef0cc0f3
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 1115893287
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8ccd3f3403200c43f100003000c300cd
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc0f3f3cc3f3f0ccf333338fce30cff33
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 1) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 1125493287
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c403103c7cf13c33c0c0c3000c0003c003033f0c
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f3c0cfcfe00cfc33f0f8c3230f8ccd3037c0df334cfe
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 1128693287
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ff1f0c4cf1f3c4f0cfc33c0c0000c0c0c30031
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3f3fb033f0cfc32f0fbccdf034ccd30c8cfe
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 1) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 1131893287
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0fc4ff1ffc7f0c000030c3c30031
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cfc3303cccfe30cbc32f0fbcfe
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 1144693287
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233343cd3f3403100003000c303f1
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf30fcff3333f8ffef0cc0f3
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 1) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 1090293327
noncomputable def c2102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf32f0cff333334fcd000030c00c4c32
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2102t⟩
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 1) c2102t.values = true := by
  decide +kernel
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 1090293347
noncomputable def c2103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf32f0cff333334fcd000030c00c4c32
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2103t⟩
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 1) c2103t.values = true := by
  decide +kernel
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 1090293367
noncomputable def c2104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cfc333cc8c333ccc0323334fcd00c40000c0030c0334c32
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2104t⟩
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  decide +kernel
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 1099893387
noncomputable def c2105tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400f103034030c0000033000fc000031
noncomputable def c2105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0c83032330c8cfcd333343ccd30f34c032
noncomputable def c2105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c2105tll c2105tlr
noncomputable def c2105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffcf3cf3ccfccff333cccf3f33cc3ccfc33030cf3c33cc0cccf320c0383c0e3c0cf3333
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2105t⟩
theorem c2105tll_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tll.values = true := by
  decide +kernel
theorem c2105tlr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlr.values = true := by
  decide +kernel
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c2105tll c2105tlr (by decide +kernel) c2105tll_closed c2105tlr_closed
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  decide +kernel
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 1109493387
noncomputable def c2106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc0333038f0ef0ccc323334fcd00c4000003030c03c4f32
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2106t⟩
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 1) c2106t.values = true := by
  decide +kernel
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 1112693387
noncomputable def c2107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3cc0333038f0ef0ccc323334fcd03c40000c300310034f32
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2107t⟩
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  decide +kernel
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 1115893387
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccd3f3403200c40f100003000c300cd
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccf33fccfcf300ccc330038c0e3c3bc33
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 1125493387
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c3430c00c40f1f303fc00003c00fc0000c
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf330f8f3e3f34c323cc8033
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 1) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 1135093387
noncomputable def c2110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf300ccc3e3cfbc3330c8ccd3f34031000030c03c4f32
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2110t⟩
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 1) c2110t.values = true := by
  decide +kernel
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 1141493387
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccd3f34031000030c03300f1
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cfc3330f8f3e00cc333
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 1) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 1144693387
noncomputable def c2112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340cd333403100003000c300f1
noncomputable def c2112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcff33f3cc0333cc8c3e3cfbc33
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2112t⟩
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tl.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112tr.values = true := by
  decide +kernel
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 1) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 1090293427
noncomputable def c2113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc323ccbf3333340310c34fc00000cc00cf0fcd
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2113t⟩
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  decide +kernel
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 1093493447
noncomputable def c2114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc32f03bccdf3c4ccd30cbc3100c4c313cf0000c00033cfcf0cf1
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2114t⟩
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  decide +kernel
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 1096693447
noncomputable def c2115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03bc33f337cf13334c32c0c7f3c00c733c000033c3cf0cf1
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2115t⟩
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  decide +kernel
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 1099893447
noncomputable def c2116tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7cda9ad9f31ad6a6b67cc9b5a9ad9f30006a6b67cc6be76c41af26f9db106bc035a9ad9f31f36db106bc6b5b6c41af26d6db106bc001b6c41af00000000100000004d9e500005b106bc035b6c41af00f9db106bc
noncomputable def c2116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6a6d89c19b6604d6cb5f3d8135b2d036604d6cb67ce0009b1d000a0026cb5ad98135b2d00000008a066f98136c707cf804db1c00f98136c706be69ad9fb26f9a6b67ec6be604db1c1f3e0009b1d
noncomputable def c2116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67015239660) c2116tll c2116tlr
noncomputable def c2116trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9be69b637c40f9a6d8df16be69b637c66d781359d9035e04d6765ad781359d97cde04d6765f37a6d884d6b5e9b621366d7a6d884d001e9b62135ad6a6d89c19b5a9b62705f36a6d89c1035e9b6213400780099d9
noncomputable def c2116trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x27b58009adb0156000120db358009adb9f0e000120e6d981365e27cf604d978b9c38000483036604d9789af98009e569be600279580f98000e269f380000e08002800058a7cf80003899ad981365e2
noncomputable def c2116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2146946777986) c2116trl c2116trr
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57620138433) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x26d8026c04d40048000), (unpackWindows 21 3 5 0x4f9c7cf8f9ee6f9b5f303e736cdad981b37cdf36bdad781af001ef9b66d6b5ad035a00340028000), c2116t⟩
theorem c2116tll_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tll.values = true := by
  decide +kernel
theorem c2116tlr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tlr.values = true := by
  decide +kernel
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67015239660) c2116tll c2116tlr (by decide +kernel) c2116tll_closed c2116tlr_closed
theorem c2116trl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trl.values = true := by
  decide +kernel
theorem c2116trr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trr.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2146946777986) c2116trl c2116trr (by decide +kernel) c2116trl_closed c2116trr_closed
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57620138433) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 1103093447
noncomputable def c2117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033f0ccc323337ccdf03803133c4f3c000033cfcf3cf1
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2117t⟩
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  decide +kernel
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 1109493447
noncomputable def c2118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfc32f03bccdf3c4ccd30cbc31fcf00310cf000030f3c3c3cf0cf1
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2118t⟩
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  decide +kernel
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 1112693447
noncomputable def c2119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7f3c00c4c31f0f033c000003c30f0f3c
noncomputable def c2119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330cbc32f038ccdf3c4c0df037ccd
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2119t⟩
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  decide +kernel
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 1115893447
noncomputable def c2120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8f323334fcd00c8cf13fc433c000030000c40cd
noncomputable def c2120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff3f0ccf33fccfcceff38f0e303bc0efc38c33
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2120t⟩
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  decide +kernel
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 1125493447
noncomputable def c2121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c4f3cfcf003130f3c3c0003c0000f033c
noncomputable def c2121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc32f0cbc3ef034ccd33c7cf13037ccd
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2121t⟩
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  decide +kernel
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
noncomputable def c2122M : Machine 4 := unpackMachine4 1128693447
noncomputable def c2122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc3330c8ccdf337c3233c4031f0c4f3c000033cfcf3cf1
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2122t⟩
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 1) c2122t.values = true := by
  decide +kernel
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 1131893447
noncomputable def c2123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0ccc323337ccdf0c803133c4f3c000033cfcf3cf1
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2123t⟩
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  decide +kernel
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 1135093447
noncomputable def c2124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc333337ccd30c803133c4f3c000033cfcf3cf1
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2124t⟩
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 1) c2124t.values = true := by
  decide +kernel
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 1141493447
noncomputable def c2125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31fcf0cfcf3f033c0000c3cf0f0f3c
noncomputable def c2125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330cbc32f0f8ccd33c7cf1f037ccd
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2125t⟩
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  decide +kernel
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 1144693447
noncomputable def c2126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc32f0f8cf1000033c00c4ccd
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2126t⟩
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  decide +kernel
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 2370293467
noncomputable def c2127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fcf2f0cfc32f334c3233cbc3100c4c313cf0000c00033cfcf0ccd
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2127t⟩
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  decide +kernel
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 3650293467
noncomputable def c2128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f33cbccd30cbcf2c0c7f3c00c733c000033c3cf0ccd
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2128t⟩
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 1) c2128t.values = true := by
  decide +kernel
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 4930293467
noncomputable def c2129tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x46746d31601198134c589da604d31600f9d1b4c5800014c51ef000053147c4000000004000000134894000146d1ef00f98134c58
noncomputable def c2129tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cec9a36936d3b0009a1d000a00268b4007a68da4d00000008a05f3b0009a1d03e74c53160119d314c589da74c5316233b0009a1d
noncomputable def c2129tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2708465208408) c2129tlll c2129tllr
noncomputable def c2129tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e9a62935f3b628da4d8ced8a36936d3b628da4d8cecda36936d3b368da4db4ec9a36934007b68da4d7cecda36934007e28da4d
noncomputable def c2129tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x238a6293633b3698a4db4ecda62934007e298a4d001eda62934008b698a4d7cec9a6293633b2698a4db4ec9a62935f3b3698a4d
noncomputable def c2129tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2322172493) c2129tlrl c2129tlrr
noncomputable def c2129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2421059803725) c2129tll c2129tlr
noncomputable def c2129trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cec9a36749f3b00099d2b4ec0026748007a68d9d2b4ec0000e08002800058a8ced8a62936d3b6298a4d8cec0000e0800880099d2
noncomputable def c2129trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1eda62748007a6989d27cec9a6274ad3b26989d2001f8a36749f3b628d9d2001eda36749f3b368d9d2b4ecda3674ad3b628d9d2
noncomputable def c2129trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3108254570962) c2129trll c2129trlr
noncomputable def c2129trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9da604d2cdc1198000b279da60002c9c0f98134b37b4ed8a6274a7638000483b4ecda62748007e2989d27ced8a627480558000483
noncomputable def c2129trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2769d3146e303e746d1b8e769d1b46e303e74c51b8c0f981346e39da746d2cdc0f9d314b379da74c52cde76981346e3
noncomputable def c2129trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67060321079) c2129trrl c2129trrr
noncomputable def c2129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2146198718930) c2129trl c2129trr
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2146244856397) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18a61b4c2698a62946d009a628d6d1a9a340048000), (unpackWindows 10 3 5 0x2d3b46767ced3b4c11981f30022003c0028000), c2129t⟩
theorem c2129tlll_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tlll.values = true := by
  decide +kernel
theorem c2129tllr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tllr.values = true := by
  decide +kernel
theorem c2129tll_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2708465208408) c2129tlll c2129tllr (by decide +kernel) c2129tlll_closed c2129tllr_closed
theorem c2129tlrl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tlrl.values = true := by
  decide +kernel
theorem c2129tlrr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tlrr.values = true := by
  decide +kernel
theorem c2129tlr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2322172493) c2129tlrl c2129tlrr (by decide +kernel) c2129tlrl_closed c2129tlrr_closed
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2421059803725) c2129tll c2129tlr (by decide +kernel) c2129tll_closed c2129tlr_closed
theorem c2129trll_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trll.values = true := by
  decide +kernel
theorem c2129trlr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trlr.values = true := by
  decide +kernel
theorem c2129trl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3108254570962) c2129trll c2129trlr (by decide +kernel) c2129trll_closed c2129trlr_closed
theorem c2129trrl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trrl.values = true := by
  decide +kernel
theorem c2129trrr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trrr.values = true := by
  decide +kernel
theorem c2129trr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67060321079) c2129trrl c2129trrr (by decide +kernel) c2129trrl_closed c2129trrr_closed
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2146198718930) c2129trl c2129trr (by decide +kernel) c2129trl_closed c2129trr_closed
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2146244856397) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 15170293467
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310cf0f3cfcf0c3c0003c0000f3c3c
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cbcf2f0ccc32f034ccdf337c32
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 16450293467
noncomputable def c2131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33c8c32f0cbcf23334031f0c4f3c000033cfcf3ccd
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2131t⟩
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 1) c2131t.values = true := by
  decide +kernel
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 17730293467
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccf230cbc32f3c80313334f3c000033cfcf3ccd
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 1090293487
noncomputable def c2133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fcccf32f0cccf33f34ccd0f3433c000030000c4c32
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2133t⟩
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  decide +kernel
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 4930293527
noncomputable def c2134tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ba604d3160055d1b4c3801574c530e0000013489400000000400000269110000018a444000005314894
noncomputable def c2134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2add8a36934ab7268da4d2adcda36934002b698a2d00014888a05d3b0009a1d000a00268b4002e298a2d
noncomputable def c2134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c2134tll c2134tlr
noncomputable def c2134tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5ba74c51b8d6e981346e35ba746d1b8c05581347470156000120d6e98000b2701574c51d1cab762989d22adc9a62748ab736989d2000b8a45629d3b0000382000a0001628002a69158a2adc002674a7638000483
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736358926925) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x62986d309a6298a51b402698a45348e28d6d1a9a340048000), (unpackWindows 6 3 5 0x1d3b2dd32adc02ac0028000), c2134t⟩
theorem c2134tll_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tll.values = true := by
  decide +kernel
theorem c2134tlr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tlr.values = true := by
  decide +kernel
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c2134tll c2134tlr (by decide +kernel) c2134tll_closed c2134tlr_closed
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tr.values = true := by
  decide +kernel
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736358926925) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 1096693547
noncomputable def c2135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1cf3c4c0f1f03c40cf1f0cf0003100000033c30cf0c031
noncomputable def c2135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cc330e3cc3bf30e0c0cb3032ff3c430cdcc337300e
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c2135t⟩
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tl.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135tr.values = true := by
  decide +kernel
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 2) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 1109493547
noncomputable def c2136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38f32303bc333f340f1333433c000003c00c4c32
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  decide +kernel
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 1112693547
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf33c38f32303bc333f3400d3334031000033c03c4c32
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 1115893547
noncomputable def c2138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccd3f3403200c40f100003000cf00cd
noncomputable def c2138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33ccff33f3ccc330038c0e3c3bc33
noncomputable def c2138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2138tl c2138tr
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2138t⟩
theorem c2138tl_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tl.values = true := by
  decide +kernel
theorem c2138tr_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138tr.values = true := by
  decide +kernel
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2138tl c2138tr (by decide +kernel) c2138tl_closed c2138tr_closed
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 1125493547
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303433c00c40f1f303fc00003c00fc0003c
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf33cc8c3e3334fcd30c8f3e
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 1128693547
noncomputable def c2140tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8a04056d1f47c46c5b47d1f11b1b8000281000147d1e50056c9f47c40000000040000001327946c6e04c9e51b16c9f47c4
noncomputable def c2140tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56a64f8d18b62fa3e8d405680098c96c5a0026324002be8fa350000fa3ca06372800991d000a00264b4ad8be8fa35
noncomputable def c2140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40170113) c2140tll c2140tlr
noncomputable def c2140trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x281326be000a0001628ad88000ba68b620002e9a2d8a64fa5d015afa3e345b16be8f8d12b62993e9763728000382
noncomputable def c2140trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5580004832b6347d1afa2d8d1f46beb94e000120e2d8c9f46be8b6204c9af8002c9f46be2b6327d1af8002d1f46be
noncomputable def c2140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745312298686) c2140trl c2140trr
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861505841361) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x147d24fa01327d1e993c0048000), (unpackWindows 8 3 5 0x6c6f16c4ad8b62d015b1b940028000), c2140t⟩
theorem c2140tll_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tll.values = true := by
  decide +kernel
theorem c2140tlr_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tlr.values = true := by
  decide +kernel
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40170113) c2140tll c2140tlr (by decide +kernel) c2140tll_closed c2140tlr_closed
theorem c2140trl_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140trl.values = true := by
  decide +kernel
theorem c2140trr_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140trr.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745312298686) c2140trl c2140trr (by decide +kernel) c2140trl_closed c2140trr_closed
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 2) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861505841361) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 1135093547
noncomputable def c2141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3330c8ccd3f34031000033c03c4f32
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2141t⟩
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  decide +kernel
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 1141493547
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd03c43f133343fc000033c03f0031
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f0cff33f3cccfe3cc8c3e3cf8ffe
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 1144693547
noncomputable def c2143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcff33f3ccf3e3cc8c3ef0ccfcd0334ccd00c40000c0033c03c4c32
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2143t⟩
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  decide +kernel
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 4930293567
noncomputable def c2144tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1d919ce74c5801d9100134c5801d9102674c5801d914ce74c5800000a6274794000074d314c30000000000010000000c53141000000000134794000079d314c30
noncomputable def c2144tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3b2364ce73a2d0000500009a2d3b23600133a2d3b23602673a2d3b23600009a1d01d91a6274c58000000000228100000a628228100000a6298a1d
noncomputable def c2144tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32511910956120) c2144tlll c2144tllr
noncomputable def c2144tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xec4ce98a4500005c5313a2d3b236c5313a2d000ec02698a453b2364d313a2d000059d313a2d3b236c4e73a2d3b236a6273a2d000054d313a2d3b2369d313a2d
noncomputable def c2144tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xec000098d2000054d31458a000059d31458a00005c531458a00000c4e8f382000ecc4e98a453b23600000382000000268f382000050000058a
noncomputable def c2144tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1016244832837) c2144tlrl c2144tlrr
noncomputable def c2144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1040372560509485) c2144tll c2144tlr
noncomputable def c2144trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3b2369d3145e23b236c4e745e23b236a62745e23b2364d3145e23b236026745e23b2364ce745e2000ec9d3138d2000ecc53138d23b236001345e23b2369ce745e2
noncomputable def c2144trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1d91c4e98b4f01d9102698b4f01d914ce98b4f01d919ce98b4f000070013463f646c700000483000ab0000048301d9100000b2700007a627463f
noncomputable def c2144trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1040373236450786) c2144trll c2144trlr
noncomputable def c2144trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x646cbc53139d3646cba62739d3646cb4d3139d3646cb9d3139d3646cb4ce739d3646cb9ce739d3646cb000099d3646cb001339d3646cb026739d3646cbc4e739d3
noncomputable def c2144trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x646cba62989d3000abc4e989d3646cbc4e989d3000aba62989d3000ab9ce989d3646cb026989d3000ab4ce989d3646cb4ce989d3646cb9ce989d3
noncomputable def c2144trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 734479878611) c2144trrl c2144trrr
noncomputable def c2144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32511395203919) c2144trl c2144trr
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1014907353298) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 4 5 0xa6298c4e989ce984ce9802698c53149d3144d314a6274c4e749ce744ce740267400134c53139d3134d313a6273c4e739ce734ce7302673001330000900000), (unpackWindows 6 4 5 0x3b23601d91000ec000070000500000), c2144t⟩
theorem c2144tlll_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144tlll.values = true := by
  decide +kernel
theorem c2144tllr_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144tllr.values = true := by
  decide +kernel
theorem c2144tll_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32511910956120) c2144tlll c2144tllr (by decide +kernel) c2144tlll_closed c2144tllr_closed
theorem c2144tlrl_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144tlrl.values = true := by
  decide +kernel
theorem c2144tlrr_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144tlrr.values = true := by
  decide +kernel
theorem c2144tlr_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1016244832837) c2144tlrl c2144tlrr (by decide +kernel) c2144tlrl_closed c2144tlrr_closed
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1040372560509485) c2144tll c2144tlr (by decide +kernel) c2144tll_closed c2144tlr_closed
theorem c2144trll_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144trll.values = true := by
  decide +kernel
theorem c2144trlr_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144trlr.values = true := by
  decide +kernel
theorem c2144trl_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1040373236450786) c2144trll c2144trlr (by decide +kernel) c2144trll_closed c2144trlr_closed
theorem c2144trrl_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144trrl.values = true := by
  decide +kernel
theorem c2144trrr_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144trrr.values = true := by
  decide +kernel
theorem c2144trr_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 734479878611) c2144trrl c2144trrr (by decide +kernel) c2144trrl_closed c2144trrr_closed
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32511395203919) c2144trl c2144trr (by decide +kernel) c2144trl_closed c2144trr_closed
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 3) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1014907353298) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 8770293567
noncomputable def c2145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffccc0f2f0cfcf330c8ccd3f3433c000003c00c4f32
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2145t⟩
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  decide +kernel
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 10050293567
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fffccc0ffccc0f2f0cfcf330c8ccd3f34031000033c0034f32
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 15170293567
noncomputable def c2147tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3433c00c4c0df303fc00003c00fc0003c
noncomputable def c2147tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cffcf3ffccc3f03cbc333f34c323ccbf33
noncomputable def c2147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2147tl c2147tr
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2147t⟩
theorem c2147tl_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tl.values = true := by
  decide +kernel
theorem c2147tr_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147tr.values = true := by
  decide +kernel
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2147tl c2147tr (by decide +kernel) c2147tl_closed c2147tr_closed
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 19010293567
noncomputable def c2148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff33cc8fcd30c8031000033c33340f2
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2148t⟩
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 1) c2148t.values = true := by
  decide +kernel
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 21570293567
noncomputable def c2149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf323334fcd30c83fc000033c03f0031
noncomputable def c2149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33ffcf30fcbc33fccfff3
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2149t⟩
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tl.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149tr.values = true := by
  decide +kernel
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 1) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 22850293567
noncomputable def c2150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cffff330fff3303cbc33f3ccc323334fcd00c40000c0033c0334f32
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2150t⟩
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  decide +kernel
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 1093493587
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f373fc00c43f10cf333c0000300c0f30fc
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcc0f333cfcf33f3bc3330c8f32333bf33
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 1096693587
noncomputable def c2152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd333400dc03730d0cf00310000c003c003f1
noncomputable def c2152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff3303cfcf33338fce3f34c323ccbc33
noncomputable def c2152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2152tl c2152tr
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152tl_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tl.values = true := by
  decide +kernel
theorem c2152tr_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152tr.values = true := by
  decide +kernel
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2152tl c2152tr (by decide +kernel) c2152tl_closed c2152tr_closed
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 1109493587
noncomputable def c2153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff303cfcf3f0cccce3f3bf3330c8ccd3f34031000033c0fc4f32
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2153t⟩
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  decide +kernel
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 1112693587
noncomputable def c2154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcc0f3f3cfc333338fcefcccc323334fcd0fc40000cf00310c34f32
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2154t⟩
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  decide +kernel
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 1115893587
noncomputable def c2155tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ccd3f3403200c43f100003000cf00cd
noncomputable def c2155tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff3303cfcf330cfc330c38cce3f38f33
noncomputable def c2155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2155tl c2155tr
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2155t⟩
theorem c2155tl_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tl.values = true := by
  decide +kernel
theorem c2155tr_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155tr.values = true := by
  decide +kernel
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2155tl c2155tr (by decide +kernel) c2155tl_closed c2155tr_closed
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 1141493587
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccd3f34031000033c0ff03f1
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf30fcff3333f8ffef0cc0f3
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 1) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 1144693587
noncomputable def c2157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccd0f3403100003000cf03f1
noncomputable def c2157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc0f3f3cfc333cc8cfe3ffbf33
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2157t⟩
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tl.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157tr.values = true := by
  decide +kernel
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 1) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 1090301207
noncomputable def c2158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf32f0cff333334fcd00000310c34c32
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2158t⟩
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  decide +kernel
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 2373509207
noncomputable def c2159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc7c310cc4f31c30003100030000300c31
noncomputable def c2159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cf0efc3bc3333cbcf2f334c32f0c830e
noncomputable def c2159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2159tl c2159tr
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159tl_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tl.values = true := by
  decide +kernel
theorem c2159tr_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159tr.values = true := by
  decide +kernel
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2159tl c2159tr (by decide +kernel) c2159tl_closed c2159tr_closed
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 3653509207
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33373313cc7f3100c703100000c0c300331
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3c3bf0ef0cc30e30c8cf2f3cb30e
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 4933509207
noncomputable def c2161tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc40031f00c40331c0300c3c000003000000303c3c0
noncomputable def c2161tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c032cc334f3cdfcf37c0cdcfcc4ff31ffcc430cd
noncomputable def c2161tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c2161tll c2161tlr
noncomputable def c2161trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30e3cfcbf3f2f003830f2cc0c8f332fcccb30f2
noncomputable def c2161trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf3c0cff0f33c03fff0e0fc3b3f0e3fc3b3033
noncomputable def c2161tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c2161trl c2161trr
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2161t⟩
theorem c2161tll_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tll.values = true := by
  decide +kernel
theorem c2161tlr_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tlr.values = true := by
  decide +kernel
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c2161tll c2161tlr (by decide +kernel) c2161tll_closed c2161tlr_closed
theorem c2161trl_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161trl.values = true := by
  decide +kernel
theorem c2161trr_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161trr.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c2161trl c2161trr (by decide +kernel) c2161trl_closed c2161trr_closed
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 2) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 6213509207
noncomputable def c2162tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf10cc4f31fcc403130c40c00003000c303c31
noncomputable def c2162tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f3c3bf0ec0cfcf2f03bc32f334c3233c830e
noncomputable def c2162t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2162tl c2162tr
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2162t⟩
theorem c2162tl_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tl.values = true := by
  decide +kernel
theorem c2162tr_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162tr.values = true := by
  decide +kernel
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2162tl c2162tr (by decide +kernel) c2162tl_closed c2162tr_closed
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 12613509207
noncomputable def c2163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf337f310cc4f3103c403130c40c00003000c303c31
noncomputable def c2163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cfc33003c30e3c3bcf2f0c8cf2303bf0e
noncomputable def c2163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2163tl c2163tr
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163tl_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tl.values = true := by
  decide +kernel
theorem c2163tr_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163tr.values = true := by
  decide +kernel
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2163tl c2163tr (by decide +kernel) c2163tl_closed c2163tr_closed
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part061
