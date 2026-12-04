import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c849M : Machine 4 := unpackMachine4 524317467
noncomputable def c849tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ca4001e9200f90007a487be4001e9224f90007a48000083ade51f2900eba400000000040000035071000000002de500078007a48
noncomputable def c849tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef900eb7dc93de03adf71f2780eb7dc03e403adf700f780eb7dc7be546e69224f951b9a48001e03adf71ef780eb7dc
noncomputable def c849tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66926123592) c849tlll c849tllr
noncomputable def c849tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8388a064f7b72b7dc7c9edcadf700000002281001edcadf700f7b72b7dc03e475adf71ef91d6b7dc93e475adf71ef7b72b7dc
noncomputable def c849tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf91d74bc903e403d2f25ef900f4bc993e403d2f264f780f4bc9001e03d2f240f780f4bc97bde03d2f25f2780f4bc9
noncomputable def c849tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1001149) c849tlrl c849tlrr
noncomputable def c849tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540742555612) c849tll c849tlr
noncomputable def c849trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x146a0e080f900003827ca40000e0a52900003827bdedcd2f264f7b734bc993e475d2f24007b734bc903dedcd2f25f27b734bc9
noncomputable def c849trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef7800792e7ca47a37288007800092e03de001e4b9f29000091e000ad41d629ef9000091e93e400024780f951a891e
noncomputable def c849trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090058) c849trll c849trlr
noncomputable def c849trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x252800075d27bdf46e64ba4f7d1b992e7ca403d20d9f2780eb92e7c9e001e4ba4f9000792e001ed41e4b80f7d1b992e
noncomputable def c849trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1e8d4037bef46e574a4fbd1b95d27be47a36599f2b80eb5d27bee001d74a4fb80075d27cae001d7480fbd1b95d2
noncomputable def c849trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67511547346) c849trrl c849trrr
noncomputable def c849tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2540338968878) c849trl c849trr
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128455617481) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa37203d0f4680eba350d41c0038000), (unpackWindows 10 3 5 0x1f2949f27be407c9f27c9ef7bde07bc0078000), c849t⟩
theorem c849tlll_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tlll.values = true := by
  decide +kernel
theorem c849tllr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tllr.values = true := by
  decide +kernel
theorem c849tll_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66926123592) c849tlll c849tllr (by decide +kernel) c849tlll_closed c849tllr_closed
theorem c849tlrl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tlrl.values = true := by
  decide +kernel
theorem c849tlrr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tlrr.values = true := by
  decide +kernel
theorem c849tlr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1001149) c849tlrl c849tlrr (by decide +kernel) c849tlrl_closed c849tlrr_closed
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540742555612) c849tll c849tlr (by decide +kernel) c849tll_closed c849tlr_closed
theorem c849trll_closed : every (GhostNGram.checkLocal c849M c849S 2) c849trll.values = true := by
  decide +kernel
theorem c849trlr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849trlr.values = true := by
  decide +kernel
theorem c849trl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090058) c849trll c849trlr (by decide +kernel) c849trll_closed c849trlr_closed
theorem c849trrl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849trrl.values = true := by
  decide +kernel
theorem c849trrr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849trrr.values = true := by
  decide +kernel
theorem c849trr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67511547346) c849trrl c849trrr (by decide +kernel) c849trrl_closed c849trrr_closed
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2540338968878) c849trl c849trr (by decide +kernel) c849trl_closed c849trr_closed
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128455617481) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 588317467
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833dc0c80fc0000cc03f00031
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0cc0e3ccb0f2cfc8f0e
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 716317467
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc4f3fcfcff000310ccf000fc00003c0c00c30033fc
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc300e3c33bf0ce3c3cbf0f2c00c8c0320c0cbc00e
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 844317467
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33038f0ec3cb3323ccb3f2c0c80310cf4fc00000cc003f0c32
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 1036317467
noncomputable def c853tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f2780eb7dc7bde03adf724f780eb7dc001e03adf724f90007a487ca4001e9200f780eb7dc03e4001e921f2c00eba40001e001e920000000b7940000000040000051a91000000d4ade51ef90007a48
noncomputable def c853tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7c9e03d2f240f900f4bc97bde03d2f2400780f4bc903de03d2f264f780f4bc90000d488a064f91d6b7dc00000008a040f91d6b7dc7be403adf724f900eb7dc7be475adf7000000f46bd
noncomputable def c853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66841393116) c853tll c853tlr
noncomputable def c853trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3e47a37098007800092e93e40002478002d1a958a7be40002479f29000091e94a40000e080f900003827ca40000e09ef91d74be193e403d2f240f91d74be193e475d2f84002800058a
noncomputable def c853trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7cae03ad7480001e8d48393ee001d7480fb80075d27bee001d749f2b80075d27cb003d20d8007d1a992e7c9e03ae4b9f27800792e7bde001e4ba4f7800792e93e4001e4ba58800075d2
noncomputable def c853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66437806382) c853trl c853trr
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128425733065) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7a1e8d01d746a40038000), (unpackWindows 11 3 5 0xf961f2949f27be407c9f27c9ef7bde07bc0078000), c853t⟩
theorem c853tll_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tll.values = true := by
  decide +kernel
theorem c853tlr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tlr.values = true := by
  decide +kernel
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66841393116) c853tll c853tlr (by decide +kernel) c853tll_closed c853tlr_closed
theorem c853trl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853trl.values = true := by
  decide +kernel
theorem c853trr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853trr.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66437806382) c853trl c853trr (by decide +kernel) c853trl_closed c853trr_closed
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128425733065) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 1100317467
noncomputable def c854tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x24f780eb7dc7c9e03adf70af780eb7dc7ca4001e92005780eb7dc7bde03adf70af90007a487be4001e92005c00eba4000000000400000000b794001e001e9224f90007a48
noncomputable def c854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c9e03d2f24af900f4bc92bde03d2f25ef780f4bc993de03d2f2400051a9281000003d1af40029d6b7dc7be403adf724f900eb7dc00000008a0405780f4bc9
noncomputable def c854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754036160476) c854tll c854tlr
noncomputable def c854trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e00024b8af7800792e93e40002479f29000091e000a7a3709a5290000382000a00016280f9000038293e403d2f240029d74be17ca40000e09ef9000091e
noncomputable def c854trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16e03ad7480001e8d4837bee001d74a4fb80075d27cae001d74805c00f48362e20001d748af9000792e93de001e4b9f27800792e015e03ae4b8afb80075d2
noncomputable def c854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022108462) c854trl c854trr
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128425733065) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf43d1a03ac0038000), (unpackWindows 13 3 5 0xb87ca527c9ef915f27c9f27bdef795ef015e003c0028000), c854t⟩
theorem c854tll_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tll.values = true := by
  decide +kernel
theorem c854tlr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tlr.values = true := by
  decide +kernel
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754036160476) c854tll c854tlr (by decide +kernel) c854tll_closed c854tlr_closed
theorem c854trl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trl.values = true := by
  decide +kernel
theorem c854trr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854trr.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022108462) c854trl c854trr (by decide +kernel) c854trl_closed c854trr_closed
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128425733065) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 1164317467
noncomputable def c855tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1f2780eb7dc7bde03adf724f780eb7dc001e03adf724f90007a487ca4001e9200f780eb7dc03e4001e92252c00eba40001e001e920000000b794000000004000003527100000093ade51ef90007a48
noncomputable def c855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x949e03d2f240f900f4bc993de03d2f240f780f4bc97bde03d2f25f2780f4bc9000003d1af4000000228100009388a064f900eb7dc03e403adf71ef900eb7dc7ca475adf7000780f4bc9
noncomputable def c855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553224804316) c855tll c855tlr
noncomputable def c855trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7ca47a37098007800092e7ca40002479ef9000091e93e400024780f951a991e000a000162a5290000382000146a4e080f9000038293e403d2f25f291d74be17ca40000e08002b52758a
noncomputable def c855trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x94ae03ad7480001e8d48393ee001d7480fb80075d27bee001d749f2b80075d294b003d20d8007b52792e949e03ae4b9f27800792e7bde001e4ba4f7800792e93e4001e4ba58800075d2
noncomputable def c855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66437806382) c855trl c855trr
noncomputable def c855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128425733065) c855tl c855tr
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3d0f4680eba352d49c0038000), (unpackWindows 12 3 5 0x94b0f94a4f93df203e5293df27c9ef7bde07bc0078000), c855t⟩
theorem c855tll_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tll.values = true := by
  decide +kernel
theorem c855tlr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tlr.values = true := by
  decide +kernel
theorem c855tl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553224804316) c855tll c855tlr (by decide +kernel) c855tll_closed c855tlr_closed
theorem c855trl_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trl.values = true := by
  decide +kernel
theorem c855trr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855trr.values = true := by
  decide +kernel
theorem c855tr_closed : every (GhostNGram.checkLocal c855M c855S 2) c855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66437806382) c855trl c855trr (by decide +kernel) c855trl_closed c855trr_closed
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 2) c855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128425733065) c855tl c855tr (by decide +kernel) c855tl_closed c855tr_closed
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 1228317467
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf0e03cf3f23ccb0f23038c320cf703203f00003300fc000c7332
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 1487365467
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bcce30c8cf23cc7f3100cbcf2
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 1) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 2767365467
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bcce30c8cf23cc7f3100cbcf2
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 1) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 4047365467
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bcce30c8cf23cc7f3100cbcf2
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 1) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 5327365467
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f00f333bcce000ccf2f3c80323cc7f3130c8c0e
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 9167365467
noncomputable def c861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c31c0c4c31fff33fc3ff0031f3f30fc33f30c000000c003f03fc
noncomputable def c861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f00f3338c0ef03bcce33c8c32f0cbf31ccc4f3100cbcf2
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c861t⟩
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tl.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 1) c861tr.values = true := by
  decide +kernel
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 10447365467
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4331fff33fc3ff0031f3f30fc33f30c000000c003f03fc
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c03ccce303bc0ef33bc3233c80323cc7f3130cbcf2
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 15567365467
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c4c31fff33fc3ff0031f3f30fc33f30c000000c003f03fc
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00f03f3338c0ef03bcce33c8c32f0cbf31ccc4f3100cbcf2
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 16847365467
noncomputable def c864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcc0e333bcce30c8cf23cc7f3100cbcf2
noncomputable def c864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c864tl c864tr
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c864t⟩
theorem c864tl_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tl.values = true := by
  decide +kernel
theorem c864tr_closed : every (GhostNGram.checkLocal c864M c864S 1) c864tr.values = true := by
  decide +kernel
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c864tl c864tr (by decide +kernel) c864tl_closed c864tr_closed
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 21967365467
noncomputable def c865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331ccc40313ff3ffcc0c70fc0ff30c000000c003f33fc
noncomputable def c865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c0fccce303bc0ef338c3233cbcf1fcc4cf100cbcf2
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c865t⟩
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  decide +kernel
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 23247365467
noncomputable def c866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcc0e333bcce30c8cf23cc7f3100cbcf2
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c866t⟩
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tl.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 1) c866tr.values = true := by
  decide +kernel
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 24527365467
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f31c0c7ffc00c4331cff30fc0ff30c000000c003f0ffc
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c0ff003f338003330f00e3038cf200c8c32f3c8cce
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 1) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 399437467
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c8c0e000c0310000c0003f000d
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 399501467
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300300f4c3230380310000c0003f00f1
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 399517467
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38f32303b00300f40fc00c43000000c003c00c32
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 527365467
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303b00300c400003f0c32
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 4431365467
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc7f33100cc7f3fc000c433310cff000fc00ff0c0c00000000c0f0300f3fc
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00f0c00ff0ce3000c000f0c33bf0f20c03830f2c00c830323c3c8f0ce
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 2) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 2) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 8271365467
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc3200000fc00c4c0e
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 9551365467
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300cc3200000fc00c4c0e
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 10831365467
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f300c00f3338cf2303b00300c80310cc40fc00000c00ff0c32
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 22351365467
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f100000fc00c4c32
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 23631365467
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf20cc4c3203c83fc00003c003f0031
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0033038cce3f38c03
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 1) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 719429467
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cc30320c0380031000033000003f0c00d
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 2) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 719501467
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03b03df3c403d30cb0f1c0c40f1c3f000030000fc00c4cf1
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 719517467
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cfcf3f0031f0f00fc0000c0030f30fc
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3303bc0ec0f4c32f0cb033
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 1039381467
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330c34c3230380310000cc003f00f1
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1039413467
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33330c80310c34fc00000cc003f0f32
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1039421467
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33330c80310c34fc00000cc003f0f32
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1039453467
noncomputable def c884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccc3230380310000cc003f033d
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c884t⟩
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  decide +kernel
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 1039461467
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b03330c8f3dfcf4c0ef3c403133c7cc00000cc003f033d
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 1039501467
noncomputable def c886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f33c38f32303b0330cf403103c4fc00000cc003f0c32
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c886t⟩
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  decide +kernel
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 2447365467
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cc0e30c8cf2333b3fc00c70fc00000fc0ff3031
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 3727365467
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c03cc0e30c8cf2333b3fc00c70fc00000fc0ff3031
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 5007365467
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313ff3ffc00c70fc0ff30c000000c003f33fc
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03cc0e333bcce30c8cf23cc7f3100cbcf2
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 1) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 10127365467
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7ffc00c4c31f3f03fc00000fc33f0ffc
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc0ef0c8cf2f3cbc0e
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 11407365467
noncomputable def c891t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0e333b03300c4c3200000fc0ff0cf2
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c891t⟩
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  decide +kernel
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 12687365467
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380ce3fc80f233c8c0e30c80310cc40fc00003c00ff0f32
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cf0c3c00fc03f30fc3cf3333ccf0333f3803330cf3f3
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 16527365467
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x31c0c73fc3ff3ffc33f3cfc00000fcc3f03fc
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b033f3c8c0e30cbc3233cbc0e
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 17807365467
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0fcc0e30c8cf2333b3fc00c70fc00000fc0ff3031
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 19087365467
noncomputable def c895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8031c0c43fc00000fcc3f33fc
noncomputable def c895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3300fccce30380cec33b033
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c895t⟩
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  decide +kernel
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 22927365467
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c403133c4ffc00000fc0ff3ffc
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0cfc0e33cbcf23038cce
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 24207365467
noncomputable def c897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc0e333b03300c4c3200000fc0ff0cf2
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c897t⟩
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  decide +kernel
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 25487365467
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c3233c83f20ff003100003c003f0331
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff33cc3f30f38fcec0ccff3
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 5071365467
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8f31fcc433100c7031ccc4ffc0ff33fc03f000003030c0c3f3ffc
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f00ff3cc00f0f3f033333bcce0338cf2f3c8c0ec338cf3
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 8911365467
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf33038c323cc80fc000030000c4f0e
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 11471365467
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38cf20cc8f323fc80310cc40fc00000c00ff0c32
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc03f30fc33ccf3cfcf3333f3b033c3ccff3
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 15311365467
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff303803130c8cfc00000fcf3f3c0e
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 24271365467
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20cc4c3233c83fc00003c003f0031
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 1317837467
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3230f80310003c0003f0c0d
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 2597837467
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3230f80310003c0003f0c0d
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 3877837467
noncomputable def c906tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a66013eca000059e76940000013eca000000076940000000040269980001000366000040000009e7694
noncomputable def c906tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9a6767da2f269989f68bc036627da2f269980028bc0000fb3eca2699becfb280366fb3eca00d980028bc
noncomputable def c906tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58385038120) c906tlll c906tllr
noncomputable def c906tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4cd367da935b3489f6a4d001a27da9340068002a4d4cd2000a935b348002a4d4cd227da93400009f62810367679d31000000022810366279d31269980074c40366001d31269989e74c49a67679d31000059f6281
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58479044796) c906tll c906tlr
noncomputable def c906trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4cd2013e679b34800099e001a0002679b38800038a001b67da934002800038a4ce20000e29334800099e
noncomputable def c906trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1427d9f4933500027d26cd40009f48006becf99e001a013e679334becf99e6cd2fb3e67800500027d2
noncomputable def c906trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1869519059358) c906trll c906trlr
noncomputable def c906trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfb514dc0d9bed4527000001514dc0d980545276ce2fb3cf6a69980545279a66fb5149c002becf3da4ce2013cf69b38804f3da6cd567d9f49b3509f67d2001567d9f4933559f67d2000a013cf69338becf3da
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319907583954) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1869613066829) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2cfb09f67d9e013c0010000), (unpackWindows 6 3 5 0xd9cd33001ad9a53348000), c906t⟩
theorem c906tlll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlll.values = true := by
  decide +kernel
theorem c906tllr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tllr.values = true := by
  decide +kernel
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58385038120) c906tlll c906tllr (by decide +kernel) c906tlll_closed c906tllr_closed
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tlr.values = true := by
  decide +kernel
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58479044796) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trll_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trll.values = true := by
  decide +kernel
theorem c906trlr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trlr.values = true := by
  decide +kernel
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1869519059358) c906trll c906trlr (by decide +kernel) c906trll_closed c906trlr_closed
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906trr.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 2) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319907583954) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 2) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1869613066829) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 7717837467
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3230f80310003c0003f0c0d
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 8997837467
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc3230f80310003c0003f0c0d
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 10277837467
noncomputable def c909tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3f2285b4c00fa8acc99c03ebab326700000009794000000004000fa80001000001661c40000030e9794
noncomputable def c909tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7d560142d5400030e2281001e000ad56abac2da85803ea2b757300faeadd5ccaaea000a1600000002281
noncomputable def c909tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67891195184) c909tll c909tlr
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16d598fc0faea1662f000001598fdf55db56af6001f0b33359f558056af603ea28598bdf598056eb2001e0002a98007d987aa6000a0001228007c2dab6500002b30e080006acc382000b661d229f59db56eb2
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153350761301) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x85b56d5b50b0a1600ad6d400286acc1599661c0010000), (unpackWindows 4 3 5 0x3ea003df558000), c909t⟩
theorem c909tll_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tll.values = true := by
  decide +kernel
theorem c909tlr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tlr.values = true := by
  decide +kernel
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67891195184) c909tll c909tlr (by decide +kernel) c909tll_closed c909tlr_closed
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 2) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153350761301) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 15397837467
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c403130c4cfc0003c0003f3cfc
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc3ef034c32f0cbc3e
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 16677837467
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3230f80310003c0003f0c0d
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 20517837467
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7cfc0ff0031f0f00fc0003c000300cfc
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfe00fcc3f33c8c3ef034c32f0cbc3e
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 21797837467
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3034c3230f80310003c0003f00f1
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 23077837467
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d00c43fcfff033133f3c3c03f03c00003c0030f3cfc
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ffffbcfe3ff803f03f8c3ef0f8cf2f0c80f23fc8cfe
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 1317917467
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f4c3230f80fc0003c0000f0031
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 7717917467
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf80cf3cc8f3d30c8c3e00c7cc003f03000003c00fc00c3d
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 8997917467
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd8aa754bc8a620009f300d88a754bc0362001d2f22988a754bc8a62a9d52f00000a756940000a9d5a500d880001000000000040229880001000000001da5229880074bc
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b148a6a9c5001a29aa71400680029c54c52000a715b1480029c54c5229aa7140000002281000029a8a06298aa6a7cc8a6229a9f300d88a6a7cc0362a9a9f300002a6a281
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58116286412) c917tll c917tlr
noncomputable def c917trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2cd53aaa4c5f354eaa93178053aaa001a00022780028053aaa6c5e014eaa9b17800038a4c520002278002800038a6c52a9aa714006aa6a9c54c5e0000e29b14800089e
noncomputable def c917trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x14d4dc0004d535370362014d49e298cd535270363354d49db14cd538d6001b354e35800680538d64c52014e359b1480538d64c53354e35a2988053527
noncomputable def c917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861815188138) c917trl c917trr
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311217461701) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26a9805354d429a80010000), (unpackWindows 6 3 5 0xd8c531001ad8a53148000), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58116286412) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917trl_closed : every (GhostNGram.checkLocal c917M c917S 2) c917trl.values = true := by
  decide +kernel
theorem c917trr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917trr.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 2) c917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861815188138) c917trl c917trr (by decide +kernel) c917trl_closed c917trr_closed
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 2) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311217461701) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 10277917467
noncomputable def c918tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xaaea0025712aba8ae95c4aaf37d5f4c2abc8057d3003f2015f4c00fcdf57d3003ea2bb267000000097940000c3a5e500fa800010000000000402aba80001000001761c4000faeaec99c
noncomputable def c918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e2beaf95755eafabe55d562beaf95f558002bd5001e000af55f558afabe50000c388a06abaeafa8dc00000008a06aba80028dc03ea2bf57300faeafd5ccaaea2bea3717558002bd5
noncomputable def c918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936393340356) c918tll c918tlr
noncomputable def c918trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7d677d5fac97558aeccd65d577d5ea98007dd87aa65d56015ea99f598057eb25d560002a99758800048a000b761d2280006aec382001fabeaf940000aec382000a00012280078000aa6
noncomputable def c918trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15d8fc0005f5763faaeb7d5d8beaba805762f03ea015d8bc0fadf5762f7d56015ebd975880574ea5d637d5d3a9f55eaeccd6001e2bb3359755eaeccd6001fabb3359f55df57af6
noncomputable def c918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153266466006) c918trl c918trr
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153367186405) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6afa15f57d5c02beaec15d9761c0010000), (unpackWindows 6 3 5 0xfad575001efaad7558000), c918t⟩
theorem c918tll_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tll.values = true := by
  decide +kernel
theorem c918tlr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tlr.values = true := by
  decide +kernel
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936393340356) c918tll c918tlr (by decide +kernel) c918tll_closed c918tlr_closed
theorem c918trl_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trl.values = true := by
  decide +kernel
theorem c918trr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918trr.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 2) c918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153266466006) c918trl c918trr (by decide +kernel) c918trl_closed c918trr_closed
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 2) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153367186405) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 14117917467
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4cfcf3f3c3c0003c0030f00fc
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ef0f4c32f0cbc3e
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 15397917467
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230f80310003c0003f0c3d
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 16677917467
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3230f80310003c0003f0c3d
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 20517917467
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33130f7ffc0ff0ffc00c40fc33f03c00003c00f0f3cfc
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffef3f8ffe03fcc3ef0f8cf230cbc323fc8cfe
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 21797917467
noncomputable def c923tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6e2aae35005b80028d4bc6e000a35005b8aab8d40000001da5005b80074c400000000402e99800010003660000402f1b80074c4
noncomputable def c923tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8de22aaeb740068002acd000a2aaeb74b788aabadd0000babca04b748002acdbc6ebaae350000000228100002aaca063748002acd
noncomputable def c923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24610781396) c923tll c923tlr
noncomputable def c923trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2de20156eba374800099e001a00026780028055bae2de20000e2a378800038a2de2baaeb76378aeabadd000a0000e28b74800099e
noncomputable def c923trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f1bd5755c7bc6e015569c00000555b7016f55d571c00055757972de355d6eba378d575bae000b55d6ef805b80555a7
noncomputable def c923tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437528509358) c923trl c923trr
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 720026333) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2aba80555d562aac0010000), (unpackWindows 9 3 5 0x5e37016f1bc4b78800d8dd25ba40028000), c923t⟩
theorem c923tll_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tll.values = true := by
  decide +kernel
theorem c923tlr_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tlr.values = true := by
  decide +kernel
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24610781396) c923tll c923tlr (by decide +kernel) c923tll_closed c923tlr_closed
theorem c923trl_closed : every (GhostNGram.checkLocal c923M c923S 2) c923trl.values = true := by
  decide +kernel
theorem c923trr_closed : every (GhostNGram.checkLocal c923M c923S 2) c923trr.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 2) c923tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437528509358) c923trl c923trr (by decide +kernel) c923trl_closed c923trr_closed
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 2) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 720026333) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 23077917467
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4ffcfff0331f3f00fc33f03c00003c00f0f03fc
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ff80ff33f8c3ef0f83f2f0c8cf23fcbcfe
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 239381467
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c40fc0000cc0f3030fc
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3230fbf0d0c3730d3c37032
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 239397467
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d00c70310c340fc0000cc0f3030fc
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3300fc03030c03efc3703230c8c3e
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 239413467
noncomputable def c927tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2acadb13c3003ea7c4f0c2acacf13c3003eb3c4f0c011a8007c2000000000400000000b894ab2a001f082aca9f13c30
noncomputable def c927tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13c4def00fadb16c3000007c4def00facf16c30ab2a7c5b0c00fa9f16c30ab2b3c5b0c2acadb16c30
noncomputable def c927tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67338583088) c927tlll c927tllr
noncomputable def c927tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x655989e2d55f5600f8b55002203e2d54000000228100013c59ef00005b167bc00007c59f1195600f8b55
noncomputable def c927tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65580002a7a3540000382000a0001628007e2d8b55001f89e2d5595662d8b557d598b62d559540000382
noncomputable def c927tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153492482901) c927tlrl c927tlrr
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 95500220) c927tll c927tlr
noncomputable def c927trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65598b62b39f566278ace001f89e2b3800780f8ace00220002ab995600f8ace7d5803e2b399566278ace
noncomputable def c927trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65598b62769f5662789da001f89e276800780f89da001f8b62b3995600f89da7d5803e276995662789da
noncomputable def c927trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153492875982) c927trll c927trlr
noncomputable def c927trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xab2b3c4d98eaca9f1366303ea7c4d98eaca8007663001f8b6276aaca8000403046a000100c0fa8007663
noncomputable def c927trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3eb6c5998c0facf16663ab2b6c5998c0fa9f16663ab2b6c4d98c0fadb13663ab2a7c5998eacacf16663
noncomputable def c927trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67325998691) c927trrl c927trrr
noncomputable def c927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153492875738) c927trl c927trr
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153389230750) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x18b6313c00f8b62d3c58f8b5b139e267c4c0038000), (unpackWindows 8 3 5 0x46a07d6aca8011001efab19560000), c927t⟩
theorem c927tlll_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlll.values = true := by
  decide +kernel
theorem c927tllr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tllr.values = true := by
  decide +kernel
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67338583088) c927tlll c927tllr (by decide +kernel) c927tlll_closed c927tllr_closed
theorem c927tlrl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlrl.values = true := by
  decide +kernel
theorem c927tlrr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlrr.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153492482901) c927tlrl c927tlrr (by decide +kernel) c927tlrl_closed c927tlrr_closed
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 95500220) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927trll_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trll.values = true := by
  decide +kernel
theorem c927trlr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trlr.values = true := by
  decide +kernel
theorem c927trl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153492875982) c927trll c927trlr (by decide +kernel) c927trll_closed c927trlr_closed
theorem c927trrl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trrl.values = true := by
  decide +kernel
theorem c927trrr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trrr.values = true := by
  decide +kernel
theorem c927trr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67325998691) c927trrl c927trrr (by decide +kernel) c927trrl_closed c927trrr_closed
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153492875738) c927trl c927trr (by decide +kernel) c927trl_closed c927trr_closed
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153389230750) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 239421467
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3032f30c83f0d03034330df00c8ffc0003f0fcc000000f0c03cf000031
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc0cff030f0f8f0033f00fc3f2f3fcbc0f2f0ccbcf32f33c8303e
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 239453467
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc03fcf703230c80310cf7cc00000cc003f0f3d
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 239461467
noncomputable def c930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3ec0c8f3dfcf4c32f3c403133c7cc00000cc003f033d
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  decide +kernel
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 239477467
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333d00c70310cf40fc0000cc0f3030fc
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330f03efcf703230c8c3e
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 239493467
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5f177bc03e67c5f0c26c9df17c3003e77c5f0c011a8007c2000000000400000000b8949b2a001f0826c99f17c30
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65500000e09f3600f8bd5002203e2f54007e2f8bcd00000008a0593662f8bcd7cd98be2f3593600f8bd5
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32602052) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f3662f89de7cd803e277800780f89de64d98be27780088000aae000a00016299360000a9e7cd80002a7993600f89de
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e77c5d98c0f99f176639b277c5d98c0f980076639b2a000100c11a80004039b26001d98e6c99f17663
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2117044702) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2427730264962) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x317c00f8be2e7c5c0038000), (unpackWindows 9 3 5 0x2359b2a07ce6c98011001ef9b19360000), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32602052) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 2) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 2) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2117044702) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 2) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2427730264962) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 495493467
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0330c8c3e00c400003f0c3d
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 8303365467
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef00c031000003c03f0c32
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 10863365467
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c833100c83fc00000c003f0031
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0300f8c3e33fbc03
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 21103365467
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30fbc0300c400003f0c32
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 23663365467
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00cc3200000fc00c4c3e
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 751429467
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc3300f8c3ef0f8c0df0340fc0003c0000c4c32
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 751493467
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0f4c3230fbcfc00c40fc0003c0033f0c3d
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 1135421467
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf3330c8ccd3f3403100000fc0c34f32
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 6319365467
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0cfc3333fbcf230fbcfe30cbffc00c43fc00000fc3ff0cf2
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 12719365467
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e3cf8cf23cc80f23fc80310cc40fc00003c00ff0c32
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3cf0f303fc0ffc3fcf3ffcfc333ff8033fccc00f
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 25519365467
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc8c3233c83f20ff003100003c003f0331
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcfc3f33f8ffef0cccff
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 8943365467
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffc33f3cfc0ff0f3cfcf3c3c0000c3c0cf00fc
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3fbc33f03cc3ef0f8cf230cbc32f3c8cfe
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 11503365467
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf8f3e3fc8f3233c8c3e30c80310cc40fc00000c00ff0332
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33ff0f333c3cfffcfcf33fcff333ffbc3333cfc0f
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 21743365467
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff3cfc00000fc33f03fc
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30fbc3e33fbc33
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 24303365467
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0ccc3200000fc00c4c3e
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 18495365467
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200000fc00c4c3e
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 19135365467
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3333fbcfe30c800003f003130f8c3f
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 3845773487
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc00000c033030fc
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33cb00e303f032ccc430dcc34c32
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 3848973487
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30310ff33fc00c40fc00000c033030fc
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf33cb00e303f032ccc430dcc34c32
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 3877773487
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30310cc43fccff003133000fc0000c0003030fc
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccf2c0f8c0fcc37032003700d0c34c32
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 3880973487
noncomputable def c953tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f0cc000000c0c303cc0
noncomputable def c953tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc703130c7ffc0ff33fc3ff0031
noncomputable def c953tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c953tll c953tlr
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333f03e33cbcf2303cc32fc37032cc34f31fcc430d3c37c32
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tll_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tll.values = true := by
  decide +kernel
theorem c953tlr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tlr.values = true := by
  decide +kernel
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c953tll c953tlr (by decide +kernel) c953tll_closed c953tlr_closed
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 3845781487
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c7c31f3f0031c0c40fcc3f0cc00003000f300cfc
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc32f0c8c0e3c37f0dc3c430dcc37032
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 3877781487
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f30c8c3ecc34c0d0c37032c0c70fc00c4cc00003c0003f00f1
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
