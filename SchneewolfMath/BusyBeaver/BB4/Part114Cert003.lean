import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part114
noncomputable def c335M : Machine 4 := unpackMachine4 10968713217
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0000400c10c334f3f0000c0f0303c3c0fff0
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3f3300c3c3033000c80c32000383333
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 16088713217
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccfcc330cfc00e00cb032c038cc103070c1c004030f0c00013004ccd
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 17368713217
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd00c80c100c3c300004ccd
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc33f3c800e30cfc3f
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 23768713217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccfc303f00cfc0cce0003800ce0c0cc00f20c334003200c0400303c0c00001003040cf2
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 2 3 2 0xc0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 728769237
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc0c133f403203303cc00c3c300030001
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 728769337
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccc0f30f0c3033c0cfc33cf0ffc033000c3c30fcc000c
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30c38c333ccc0320cc8cfd00040c13ff400e
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 728769437
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300c800e33f40010307cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 728769457
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333f4032003800100c3c300ff00c1
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 3288777217
noncomputable def c343tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0700100c3c300004c01
noncomputable def c343tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f703dc3f73c1c304cc10f04fc1
noncomputable def c343tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c343tll c343tlr
noncomputable def c343trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x383f2cfc80f2cff4032c0cb0f2
noncomputable def c343trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333f3ce033b0ce0f38c33
noncomputable def c343tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c343trl c343trr
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c343t⟩
theorem c343tll_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tll.values = true := by
  decide +kernel
theorem c343tlr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tlr.values = true := by
  decide +kernel
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c343tll c343tlr (by decide +kernel) c343tll_closed c343tlr_closed
theorem c343trl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trl.values = true := by
  decide +kernel
theorem c343trr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343trr.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c343trl c343trr (by decide +kernel) c343trl_closed c343trr_closed
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 4568777217
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff4cfd0ff73c1c3043c13f04f010c07301c004030f0c000130040c1
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccfcf3b0ce0f38c33c03b3f2003b0f2c0c80f20fc80ce
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 1) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 5848777217
noncomputable def c345tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1000700100c0c30f0c0301
noncomputable def c345tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20ff73fd00cb0fdcf04fc103f4cfd
noncomputable def c345tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c345tll c345tlr
noncomputable def c345trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f3b3ce00cc0ce0fcb3f2003b0ce
noncomputable def c345trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf003f00f303f0cf
noncomputable def c345tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c345trl c345trr
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c345t⟩
theorem c345tll_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tll.values = true := by
  decide +kernel
theorem c345tlr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tlr.values = true := by
  decide +kernel
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c345tll c345tlr (by decide +kernel) c345tll_closed c345tlr_closed
theorem c345trl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trl.values = true := by
  decide +kernel
theorem c345trr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345trr.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c345trl c345trr (by decide +kernel) c345trl_closed c345trr_closed
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 12248777217
noncomputable def c346tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc000013f3c0ff303c3c0f3f03ccc0fc300ccc0f030000c030300f0c03f30
noncomputable def c346tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd000c833fd0f3f403fd03ff400fd0c3f403c103c0400c103f040cfd
noncomputable def c346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 769) c346tll c346tlr
noncomputable def c346trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc3c33000cc03ce03f38303300338000e0303803f2003c80cf203fc80cce
noncomputable def c346trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c30cf03c3c3f0f0f33c3c0f00c3c300f0fccc000f0303c330f
noncomputable def c346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c346trl c346trr
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c346t⟩
theorem c346tll_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tll.values = true := by
  decide +kernel
theorem c346tlr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tlr.values = true := by
  decide +kernel
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 769) c346tll c346tlr (by decide +kernel) c346tll_closed c346tlr_closed
theorem c346trl_closed : every (GhostNGram.checkLocal c346M c346S 2) c346trl.values = true := by
  decide +kernel
theorem c346trr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346trr.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 2) c346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c346trl c346trr (by decide +kernel) c346trl_closed c346trr_closed
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 2) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 16088777217
noncomputable def c347tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c0700100c3c300007c01
noncomputable def c347tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f4fc1c3043c1cf07fc1
noncomputable def c347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c347tll c347tlr
noncomputable def c347trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fc8032cff4ffdfff7032
noncomputable def c347trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33ff3ce033b0ce0f38c33
noncomputable def c347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c347trl c347trr
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tll_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tll.values = true := by
  decide +kernel
theorem c347tlr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tlr.values = true := by
  decide +kernel
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c347tll c347tlr (by decide +kernel) c347tll_closed c347tlr_closed
theorem c347trl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347trl.values = true := by
  decide +kernel
theorem c347trr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347trr.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c347trl c347trr (by decide +kernel) c347trl_closed c347trr_closed
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 17368777217
noncomputable def c348tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8bc54a400032f152900011bb14a400022ec5290000cbb14a40000eb15299be6000ea74000000851102a6000ea75f3380001800000000060153380001800000000c8040000eac529
noncomputable def c348tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26f98eb1bbd02a68bc6ef66f9c6ecbbd9be6cbb2ef40a9c6ecbbd02a63ac6ef40a9a2ecbbd9be68bb2ef40a98eacbbd02a60022ef66f98008bbd9be63ab2ef40a9b2ecbbd
noncomputable def c348tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74388777) c348tlll c348tllr
noncomputable def c348tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7cdf565e3340055d978cd0015565e33553781178cd7cde045e335537d5978cd7cde01d633400500758cd54de01d63340a9c6f1bbd02a6cbc6ef66f9b2f1bbd9be71bc6ef400501178cd
noncomputable def c348tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x153780009a27cde0002689f37800040e00080001039537800040e001400026880055e378cd54df78de335537d6378cd7cdf765e33400556378cd7cdf58de335f37de378cd
noncomputable def c348tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1458105317581) c348tlrl c348tlrr
noncomputable def c348tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678351403965) c348tll c348tlr
noncomputable def c348trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54df58de6c9f37d6379b27cdf765e6c80055d979b254df765e6c800556379b254df565e6c9f3781179b20015565e6c800501179b254de01d66c9f3780759b254de045e6c9f37d5979b2
noncomputable def c348trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55d9764654df765d919537d5976467cde045d91800555976467cdf565d919f3780756460014045d918005007564654df78de6c9f37de379b254de01d59195378117646
noncomputable def c348trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440971186) c348trll c348trlr
noncomputable def c348trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a63ab1f7e6f98eac7df02a60021f7c0a980037d79be6000df5e6f980087df02a60000e0d537de376467cdf78dd919f37d637646001558dd919537d637646001578dd91a6f98000383
noncomputable def c348trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa9c6f17df9be71bc5f7c0a9b2f17df02a68bc5f7e6f9a2f17df9be6cbc5f7e6f9c6ec7df02a63ac5f7e6f9b2ec7df9be68bb1f7c0a9b2ec7df02a71bb1f7e6f98eb17df
noncomputable def c348trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 45536430047) c348trrl c348trrr
noncomputable def c348tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2145300084294) c348trl c348trr
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342658994) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5e37ac6f765eacb811700eb1bc5978a2f11d631bb197622ec1d5800200018000), (unpackWindows 6 3 5 0x26f981537cdea9bc0050000), c348t⟩
theorem c348tlll_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tlll.values = true := by
  decide +kernel
theorem c348tllr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tllr.values = true := by
  decide +kernel
theorem c348tll_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74388777) c348tlll c348tllr (by decide +kernel) c348tlll_closed c348tllr_closed
theorem c348tlrl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tlrl.values = true := by
  decide +kernel
theorem c348tlrr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tlrr.values = true := by
  decide +kernel
theorem c348tlr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1458105317581) c348tlrl c348tlrr (by decide +kernel) c348tlrl_closed c348tlrr_closed
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678351403965) c348tll c348tlr (by decide +kernel) c348tll_closed c348tlr_closed
theorem c348trll_closed : every (GhostNGram.checkLocal c348M c348S 2) c348trll.values = true := by
  decide +kernel
theorem c348trlr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348trlr.values = true := by
  decide +kernel
theorem c348trl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440971186) c348trll c348trlr (by decide +kernel) c348trll_closed c348trlr_closed
theorem c348trrl_closed : every (GhostNGram.checkLocal c348M c348S 2) c348trrl.values = true := by
  decide +kernel
theorem c348trrr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348trrr.values = true := by
  decide +kernel
theorem c348trr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 45536430047) c348trrl c348trrr (by decide +kernel) c348trrl_closed c348trrr_closed
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 2) c348tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2145300084294) c348trl c348trr (by decide +kernel) c348trl_closed c348trr_closed
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 2) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342658994) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 18648777217
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff4032f3f43fd3ff40c10f0400100c3c300c04cfd
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc0ce0fc800e0f38c3f
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 22488777217
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0f040fd33f430100c3c3000040c1
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30ccc3f33fc0ce03c83f200383ce
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 23768777217
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x320f04cfd0ff430100c3c3000040c1
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3ce0fc800e0338c33
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 3288785217
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c1300f70f01f3c0400c1c0007c001000c0f030000040f01
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f0c33c03cec0f38303300fcb03f2000cb00320c3c8000e
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xf0fcc00), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 4568785217
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x32c0cb0c13c040c133f4c010c0400100c3c30c007301
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcf38c33303f00ec33b3f2c3c83f200383ce
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 5848785217
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f700fd003043f01cfc0700c1c3c07000103c04f030000c0303000004cf01
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33f30cf0c0ccc3cec00ccc00f00f38c3f20003803f2cc3f40032c0fcb03ce
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 9688785217
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x4fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc83cfd0cff43ffd00cf40f3d00304003d030f430fd
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c355tll c355tlr
noncomputable def c355trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc03ce03f38303303fc8000e003c80cf200fc80c0e
noncomputable def c355trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0c33c3ccf0cf3c330f0fccc300f0f03c3f0f
noncomputable def c355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c355trl c355trr
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355trl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355trl.values = true := by
  decide +kernel
theorem c355trr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355trr.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c355trl c355trr (by decide +kernel) c355trl_closed c355trr_closed
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 12248785217
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f400c10c3f40001000c0f0300ccc00f01
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c030f0c33c303300fc8000e00f380c33
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 16088785217
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc040f013fc04f001000c0f03000007f001
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc830fdcc3f4033d3c307f0c13c0f7c33d
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc338000ef003803f2033c8fcf2ff3cbc3f2
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fff33f0c3ff303300f3bc3ce0c0cc333f
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0xfcfcc3f00), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 17368785217
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa8a2aeab502a239baad62d88e6eab502a20022ad400022ae5290000eab94a62d88008ab58b62000e674000000851102a2000e675b1380001800000000060151380001800000000c8040000e6e529
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x545a04562e9b1681158ba6c5a01ce2e800500738ba545a01ce2e800501158ba545a0002289b16800040e00140002288002000040e02a2eabaad62d8baaeab5545a0001039b1680008a2
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2394614852277) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x545b3755d19b16cdd57466c5a0455d180050115746545a0455d180054dd5746545a01cdd19b16d5d58ba001401cdd1800555d58ba545b37562e9b16cdd58ba545b57562e9b168073746
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2eab9b5e2d8baae6d702a28ab9b5c0a88e6e6d78b6239b9b5e2d8a2ae6d702a20021b5c0a880036cf8b62000db3c0a88000383545b5755d19b16d5d57468b620000e0e2d880086d7
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432180550) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1423792314) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2aeacdd5022a01cdd5722ae1cdc00200018000), (unpackWindows 6 3 5 0x22d881516c5aa8b40050000), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2394614852277) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432180550) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1423792314) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 22488785217
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f430100c3c3000040c1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3ce03c83f20038c33
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 23768785217
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3ce00380ce30cc0f233f40320c04030f0c000103043f2
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 4568793217
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdcc040c1c30700100c3c300004301
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3cc0f0f3c0cec0c80f20038c33
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 16088793217
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00c800e30cc0c100c3c300004cfd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 18648793217
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fc00ef3f40320304030f0c000133f4c33
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 23768793217
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cfd00c830100c3c3000040c1
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3300380ce0f38c3f
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 1048641337
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc00e0c38f3300c800103040cc00c03300f30332
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 2328641357
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c04c010c07301c33000100c30300333001
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00ec038c33c0c80f2c304cc100cb0f2
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 3608641357
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00e30cc0f2c304032c3c8f010c07301000403003330ccc0040c1
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 4888641357
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c04301cc0400100c00ccc333001
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c00e30cc0f2c304032c0cb0f2
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 16408641357
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf01f004301cc0400100c00ccc333001
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3c800e30cf03203070c100c80f2
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16129) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16129) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 2328641397
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x4c0cc03330cccc033c0ccf0000c0c030303c000cc
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf0730c100f0433c1ccc0400c1cc00403010cc0430c1
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12289) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3338c00e00338c0ce033c8ccf2300c800f2303c8000e
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f0c03f300f0cc3c33330c0cf303300ccf3333
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12289) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 4888641397
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2000c800c100f04c032000040ccc3333000cc000c00cf0303300301
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330fccc3c300f0cccf3333cc03c3033cc0cc00ce333c8000e033380333
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 16408641397
noncomputable def c372tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3aae01dad95c0000e0000795c75f6e0000795c03aae000ed95c0000e3b651e5400000000001800000001e5118000000947911800000e6b651e54
noncomputable def c372tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x8f223201001d76b651e6c0000000003201000003ca2320175f6e6b5ad95c03aae3b5ad95c75f6e3b5ad95c03aae6b5ad95c001d701e51e6c
noncomputable def c372tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2075250919135580) c372tlll c372tllr
noncomputable def c372tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3afb0000754903afb3b658729001d56b65872903afb6b658729001d501e58729000003ca28711000008f22871103afb00018729001d53b658729
noncomputable def c372tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xe00000ba20000401e5140e000049479140e75f6a00000c1e03afb6b651571001d53b65157103afb3b651571001d56b651571000040000040e
noncomputable def c372tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2014371452273) c372tlrl c372tlrr
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34577) c372tll c372tlr
noncomputable def c372trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x75f6e00000be275f6a3b5b2c4603aaa6b5b2c4675f6a6b5b2c4675f6a01db2c460000e94791ba203aaa000f2c4603aaa01db2c4603aaa3b5b2c46
noncomputable def c372trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xf28bb75f6e6b5b2be2001d700000383bedd70000038375f6e3b5b2be203aae01db2be275f6e01db2be203aae3b5b2be203aae6b5b2be2
noncomputable def c372trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 64518999714786) c372trll c372trlr
noncomputable def c372trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x755d7000076cb000006ca3c8bb001d7000f2dc7001d76ca3cdc7001d56b5b28bb001d501db28bb001d53b5b28bb03afb3b5b28bb03afb6b5b28bb
noncomputable def c372trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xe6ca3cadf755d76b5ad6cbbedd76b5ad6cb0000e3ca3cadf755d73b5ad6cbbedd7000ed6cb755d701dad6cbbedd701dad6cbbedd73b5ad6cb
noncomputable def c372trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2064706744276683) c372trrl c372trrr
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 64849712195771) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 60161334178) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x6ca3c6b5b23b5b201db2000f2947916b6513b65101e516b5ad3b5ad01dad000ed0000700000), (unpackWindows 7 4 5 0x3afb001d7001d575f6e03aae0000e00000), c372t⟩
theorem c372tlll_closed : every (GhostNGram.checkLocal c372M c372S 3) c372tlll.values = true := by
  decide +kernel
theorem c372tllr_closed : every (GhostNGram.checkLocal c372M c372S 3) c372tllr.values = true := by
  decide +kernel
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 3) c372tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2075250919135580) c372tlll c372tllr (by decide +kernel) c372tlll_closed c372tllr_closed
theorem c372tlrl_closed : every (GhostNGram.checkLocal c372M c372S 3) c372tlrl.values = true := by
  decide +kernel
theorem c372tlrr_closed : every (GhostNGram.checkLocal c372M c372S 3) c372tlrr.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 3) c372tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2014371452273) c372tlrl c372tlrr (by decide +kernel) c372tlrl_closed c372tlrr_closed
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 3) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34577) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trll_closed : every (GhostNGram.checkLocal c372M c372S 3) c372trll.values = true := by
  decide +kernel
theorem c372trlr_closed : every (GhostNGram.checkLocal c372M c372S 3) c372trlr.values = true := by
  decide +kernel
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 3) c372trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 64518999714786) c372trll c372trlr (by decide +kernel) c372trll_closed c372trlr_closed
theorem c372trrl_closed : every (GhostNGram.checkLocal c372M c372S 3) c372trrl.values = true := by
  decide +kernel
theorem c372trrr_closed : every (GhostNGram.checkLocal c372M c372S 3) c372trrr.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 3) c372trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2064706744276683) c372trrl c372trrr (by decide +kernel) c372trrl_closed c372trrr_closed
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 3) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 64849712195771) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 3) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 60161334178) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 17688641397
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8f0f23c0c803c1000cbf03200c07f0cc0000400cc000c00cf03c33000c1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33ffc0fc03330c0fc333f0c0cc00ce0333bfcf2033c8fcf20003bf033
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 18968641397
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x10f30fccff30ccc00c00f00333ccc
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce0fc800e0c3833203043c100c80f2
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fccf3330cfc330ccff33
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3ff0fc33f3cfccff
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1048689437
noncomputable def c375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3f3cf0f033c3cf00fc
noncomputable def c375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c375tll c375tlr
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf3333cc30e0cc800e30cffcd0f34fcd3337ffc00040c1f334032
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c375t⟩
theorem c375tll_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tll.values = true := by
  decide +kernel
theorem c375tlr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tlr.values = true := by
  decide +kernel
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c375tll c375tlr (by decide +kernel) c375tll_closed c375tlr_closed
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1048697437
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307ffc00043fc03f0cfcf3f0ffc
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334f0d3037c0d0c37f0d
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc30e00c83320038c33
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 1048705437
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340010304ffc33f3cfc0ff3ffc
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x380320cc8fcdf034ccdf337fcd
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cff0ef03830e3c38c33
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1048769437
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f3c3c00c3c3030f00fc
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0320038cfdfff00010307cfd
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 15128641537
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffc3fff0f3fc00ff033fc03ff000fc0c3f00ff0000c003f03c0f0f0fc
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc303300f380fce0c3fc03f203fc80fc103c0400c1000c8000e
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 2) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 2) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 18968641537
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c100c8301fff00010307cfc0ff00fc00c03f033f0ffc
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc0ce0fc800e0f38c3f
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 2328641557
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c13304f010c073010304001c0040fc00c3030c3f0c01
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fc0380cec3380f2c3c8032cf04fc1c0c800e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 3608641557
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1000700100c00fcc3f0301
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0cec338c3303cb0f2cf04fc100c800e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 4888641557
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c10f073013c040c1000700100c00fcc3f0301
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0cec338c3303cb0f23f04032c0c800e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 16408641557
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c1cc04f01fc07001f0070fc00c00fc0004301
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f00380cec33b03203cbfc1cf04fc100cb0f2
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 2328641577
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc1f3040c13007c01c3070fc000703c00c303003f3001
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc33003b00ef03f3f23fcbcf2c0c8cf20fcbff2
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 4888641577
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc0103070c1000700100c00fcc3f0c01
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc038c33333fff20fcb3f23fc800e
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 2328641597
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f04003203c04cffc0000400c130ff0c0fc00ff0c03c000c00ff0003f00ffc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c3ff30cfcc0ff30c33c30330c3cc03ce03fc8000e03f3803f3
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 2) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 2) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 4888641597
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3301ccc0400010c0073001303f00ffc000c00ff0003f0cffc
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc8c0f200fc8c3f203f0400320fc073f0100304c032
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfcccfce0c0cf303300f38c3ce00038c00e303380fce
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c33cfccf3c3fcfcc03c30cf03fcc3ff3cffcf30cf
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 15128641597
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103f04fffc000040f01003f0f0fc000c00ff03c0f0f3fc
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03f30c3fc33ff00f380fce00fc80ff2000383033
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 18968641597
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f203043c100cbcfc00040fc00c03f033f0301
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc3303383cef0cfc3f
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 1112689217
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc00e0c38f3300c80cd0f3400100c03300304332
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 2392697217
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c30300004301
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00ec038c33c0c80f203370cd00cb0f2
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1112713217
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc30e30ccf330cc83cd00c80c100c0001033400e
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 3672769217
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc04001c0073f000c0cf00fc0ff0
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4fc1c0f43c13c040c1c3073c1
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c394tll c394tlr
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333f3cec3383ce30cc00e0fcb3f203c83fdcff4032c3c80ce
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 4952769217
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc070013004ff000c03f0cfc0001
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f4fc103f43c13c040c1c3073c1
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x383f2cfc80f2cff4032c0cb0f2
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333f3ce033b0ce0f38c33
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 6232769217
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf010304c010c073013fc000100c03f0cfc3001
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c83fdcff40323f040fd33043c1cf070fd
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ce0f3b3ce003b00ec3c83f2cfc80ce
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf303c0cf30cc00fc03f0cf
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 2392777217
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf070c13c040c13304c010c0400100c3030c007301
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0fc0380cec3380f2c3c803203f70fdc0c800e
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 2456641217
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c30300004301
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0cec338c33c3c800e00cb03203cb00e
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 3736641217
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0ce30cc00e03cb0f2033b0c13c040c10c040300007001cc04032
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 5016641217
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c0001c007301
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f0ce30cc00ec0c80f2c3c80ce
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 8856641457
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304301cc04f01000700100c003cc0f0c01
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f033b0ce30cf0f200cb03203c800e
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 15256657217
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f01030700100c3c300004301
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033b0ce30cf0f2333403203c800e
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 15256665217
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1c004c0100c3c300004301
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0cec338c33c3c800e00cb03203cb00e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 15256673217
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c103373013c040c1000700100c0c30f0c0301
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f30ff0ce30cc03fc3c800e333403203c80ce
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 15256713217
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33403cd00004030100304f3f00ffc030f0000c0f0300cfc0fff0
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3f03ccc303f00cfc000e0033800f20ff340032033c83033
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 15256737217
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c3073013c07f01c007c0100c3c300004301
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3330fc00e033b0cec0c80f233f7cfd00cb0f2
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 15256745217
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd00cbf3d0cf4f3d33f40c130f400100c3c300c07c3d
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff338c33f0cfc0e033bcf203c8cf20038cce
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 15256753217
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f03380f20038c33f3f40c133f400100c3c300c04032
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 16536641217
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1cc04f01fc07c0100c0001c004301
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f033b0ce30cf0f200cb03203c800e
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 19096689217
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc8030d03c340301000c00c300000400c1
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33830ce033380c0e003c80cf20003800ce
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccc33333cccc3c330ff3830333c0ccfc33
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3c3f0ccfcfff33c3ccfcf33cfcc303f
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 19096769217
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xe0033800f203cf40032033c800c100f040001000c00cf000c04033d
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc3f3f3cfccfff30c0fcf0333c3cc3fce0333833ce0c0ccfcf3
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 2520641537
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc304cc13c04301cc040c1c00403c00040f000c3030c3c0c01
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf30cc0cec338c0f00380f2c3c8032cf04fc1c0cb00e
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 3800769217
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c13c040c1c3070010c070f000c00f00007301
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f0ce30ccc0fc3c800e00f403203c80ce
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 8920641217
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300380320cc800100c0330030430e
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 15320641537
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffc3cff003fc0cff00ffc0c3f0f03c003f00ff0000c003f00c0f0f0fc
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff003fc0fce0c0cc30ff0003803f203fc80fc103c0400c1000c803ce
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 89505437
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30c00e0c3803203343cd0cc800100f033c33c003030c0f303fc00c1
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 89585437
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c30f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x10c043fc3ff3ffc03f0cfc0cf0f3cfcf3cfc
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x320cc83fd3ff7ffd03f4cfd0cf4f3dfcf7cfd
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c3ce3f3bfce0338cce0fc800e0c3bcce
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 7769441477
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80c100c833c00c033000f0001
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c0c3033c00e3cc8cf23fc830e
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 10329441477
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c0c3033c00e33c8ff20c3833200c8c32000403000f033c0304f32
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 14361489217
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ff00004f3000c0c300cc0cf0
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c300fc00e0f340320cc830e
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 14361505217
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c300fc00e00c83320c380cd00040c133c003030c0f303fc03cd
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 14361513217
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc00e0c0c0c303040cd00c0c300004032
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 729489297
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300400c10cc33330c0000733300c0300330000c330300ccc3300c
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccccf3300cc00f3303cc033200038cccd303340ccd000c8030e
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 2) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 2) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part114
