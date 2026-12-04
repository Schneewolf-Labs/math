import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c855M : Machine 4 := unpackMachine4 25024783487
noncomputable def c855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff4ffd33f7c3d03f7cfd0fc4ffc00c4c3c0003c0033f0c3d
noncomputable def c855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3f300ffc3303083c203cfc3f
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tl.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 1) c855tr.values = true := by
  decide +kernel
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 25050247567
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0ce03cc3020000c3c00c40c2
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 25107855207
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f0308c0d3c340ce30c70c000c43000003000cc00f31
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 25111055207
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03cc03f0308c0d3c340ce0cc403130c73000003000c300f31
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 25114255207
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c203380f330c4c0d000300000c4302
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 25117455207
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fc3ce03080ce0ccccf13fc4031000300030c4c0d
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 25139855207
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c73c000c70c00003000cc003c0
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fc0c23cc4c0d3c340fe
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 25107871207
noncomputable def c862tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x470228162ae00018558648000281d2920000a040000002281057402e24a15764a38928000000004000004a3810055d802e246015d4a38928
noncomputable def c862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a5c4a3a74ab971264562af1c499174abc712645002a000b4f400ac702d3dd2ae5c4a2c58abc7128b1d2af1c4a2c58ab9712645
noncomputable def c862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1695328315569) c862tll c862tlr
noncomputable def c862trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1894715aba50005c2655d802e15295764a3854a0574000142815d4a3850a55d80000c08000004530200018114c0aec30005c26
noncomputable def c862trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae958946f8c000604fa9bbb140016f8eec56251be3000c0009e5c0034702797ae95894717aec30000483ae94000120c000004fa9b
noncomputable def c862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3214080810078) c862trl c862trr
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2893097193) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4a3801711c48b896251000b1c080010000), (unpackWindows 9 3 5 0x2bad2aec55c00aaaecae95762aec30000), c862t⟩
theorem c862tll_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tll.values = true := by
  decide +kernel
theorem c862tlr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tlr.values = true := by
  decide +kernel
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1695328315569) c862tll c862tlr (by decide +kernel) c862tll_closed c862tlr_closed
theorem c862trl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trl.values = true := by
  decide +kernel
theorem c862trr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trr.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3214080810078) c862trl c862trr (by decide +kernel) c862trl_closed c862trr_closed
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2893097193) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 25139871207
noncomputable def c863tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357f427d86805fc02f68a357f00bda2805fd09f61a017f00bda1800000000400000427d100000149f440357f00bda18
noncomputable def c863tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb8002f3df2920000a04000000228100013e88a06febf68d878d5fd49f61a2feb800d878bfafd8361e3c648000281
noncomputable def c863tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102897277032) c863tlll c863tllr
noncomputable def c863tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3dabcfb0f65d5fd46c3577dab8000f65bfae0017d9757f41b0d5d05fc06c357757f01b0d5d05fd06c357417f51b0d5d
noncomputable def c863tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7445302f6ae5ed27e757f000030200000114c0bdabcfb09f9bfafda4fd97dab97b4f65002f3ec27e400b97b49f9
noncomputable def c863tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3293155770213) c863tlrl c863tlrr
noncomputable def c863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3170512701) c863tll c863tlr
noncomputable def c863trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357f427d542bfb4003550afed760d542bfb5da3550afe30005ea605fd09f542817f527d50af5fc0001a5afe50005ea6
noncomputable def c863trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2fe500004830001da4fb7afed7693edebf8c000120c0007613edef5fd3ec1b3bd7f17b46ced5fc02f554afed7613ede
noncomputable def c863trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3676310066498) c863trll c863trlr
noncomputable def c863trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x357f4279babd5fc02e6eaefed7619bab05fd09e6eaefed0019bab000d3e89e5c000004fb9b0001d13ee6c17f00b9bab
noncomputable def c863trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbf95da4f3defe50005cf7bf95d84f3dfda54fb0cb7d5fd49e6eaefed7699babf69400032dfda517b4cb7
noncomputable def c863trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102897261483) c863trrl c863trrr
noncomputable def c863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805316503) c863trl c863trr
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102810780938) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x293ec27d017a5ed3b49f6139f61da37b06800d000b3e880010000), (unpackWindows 9 3 5 0x6afe05fd7f6afebfb57002f7f2afe30000), c863t⟩
theorem c863tlll_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlll.values = true := by
  decide +kernel
theorem c863tllr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tllr.values = true := by
  decide +kernel
theorem c863tll_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102897277032) c863tlll c863tllr (by decide +kernel) c863tlll_closed c863tllr_closed
theorem c863tlrl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlrl.values = true := by
  decide +kernel
theorem c863tlrr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlrr.values = true := by
  decide +kernel
theorem c863tlr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3293155770213) c863tlrl c863tlrr (by decide +kernel) c863tlrl_closed c863tlrr_closed
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3170512701) c863tll c863tlr (by decide +kernel) c863tll_closed c863tlr_closed
theorem c863trll_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trll.values = true := by
  decide +kernel
theorem c863trlr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trlr.values = true := by
  decide +kernel
theorem c863trl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3676310066498) c863trll c863trlr (by decide +kernel) c863trll_closed c863trlr_closed
theorem c863trrl_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trrl.values = true := by
  decide +kernel
theorem c863trrr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trrr.values = true := by
  decide +kernel
theorem c863trr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102897261483) c863trrl c863trrr (by decide +kernel) c863trrl_closed c863trrr_closed
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 2) c863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805316503) c863trl c863trr (by decide +kernel) c863trl_closed c863trr_closed
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102810780938) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 25107879207
noncomputable def c864tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33331cc0c40c31cf0c43f0000000330003c000031
noncomputable def c864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc733f10ffc73cf10c3c730f10f3c433f1
noncomputable def c864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212785) c864tll c864tlr
noncomputable def c864trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfce00f38c3ce03f38c0ce030343c0d00308ccce
noncomputable def c864trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc00f3000fc0f33330cc033330ccccf33
noncomputable def c864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c864trl c864trr
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c864t⟩
theorem c864tll_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tll.values = true := by
  decide +kernel
theorem c864tlr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tlr.values = true := by
  decide +kernel
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212785) c864tll c864tlr (by decide +kernel) c864tll_closed c864tlr_closed
theorem c864trl_closed : every (GhostNGram.checkLocal c864M c864S 2) c864trl.values = true := by
  decide +kernel
theorem c864trr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864trr.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 2) c864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c864trl c864trr (by decide +kernel) c864trl_closed c864trr_closed
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 25139879207
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300dc00c730310c034f3c00000033c0ccf000031
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc2cfc3430cdcc337cf0d03c370f0d33c343f0d
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f3f00cc00f3c03cfc0fe3030bc0c2303f8c033
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc003fc00ff03f30c3cf30f300fccc3f3
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196802) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196802) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 25107951207
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00f3f03cfc0ce3cc0800c2f00cf3c3dcc0f43c3dcc0c400003cc0000310c0f4f002
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0xfcc3f00), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 25088775367
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c203ccc3d00000cc00c4302
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 25088775427
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f40c203cc0fc0003c0030f0031
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 25155847327
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e03380f300c4c31000300000300c2
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 25155847527
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3100f033c00c40c00003000cc030c0
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f300fcf0e3cc40c230380ce
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 1) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 25187903207
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308c3e03cc00d0003c0000c4c0d
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 25187919207
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03ccc0d0003c0000c40c2
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 25203847367
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3e03cc30200000cc00c40c2
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071
