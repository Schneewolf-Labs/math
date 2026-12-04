import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2860M : Machine 4 := unpackMachine4 867513297
noncomputable def c2860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf0300c100c303030c30c1
noncomputable def c2860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe00fb03e33fb033
noncomputable def c2860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2860tl c2860tr
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2860t⟩
theorem c2860tl_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tl.values = true := by
  decide +kernel
theorem c2860tr_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860tr.values = true := by
  decide +kernel
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 1) c2860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2860tl c2860tr (by decide +kernel) c2860tl_closed c2860tr_closed
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 867673297
noncomputable def c2861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c30f033001
noncomputable def c2861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe300803e33fb033
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2861t⟩
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tl.values = true := by
  decide +kernel
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861tr.values = true := by
  decide +kernel
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 1) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 867833297
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c30f0330c1
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03300f8cfef3f83f3
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 867993297
noncomputable def c2863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03333fbcfe0fccc0203f70fd030403030c3c0cc30403e
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2863t⟩
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 1) c2863t.values = true := by
  decide +kernel
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 868313297
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f700c00c0c300033c0c
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc03300f8cfef3fb033
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 868633297
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080fdc3f40c100c0c30f0330c1
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf033c0f8cfef3f83f3
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 869273297
noncomputable def c2866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0100c0c30f033c01
noncomputable def c2866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe30c803e33fb033
noncomputable def c2866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2866tl c2866tr
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2866t⟩
theorem c2866tl_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tl.values = true := by
  decide +kernel
theorem c2866tr_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866tr.values = true := by
  decide +kernel
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2866tl c2866tr (by decide +kernel) c2866tl_closed c2866tr_closed
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 869433297
noncomputable def c2867tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80fdc3f40c100c0c30f0330c1
noncomputable def c2867tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03300f8cfef3f83f3
noncomputable def c2867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2867tl c2867tr
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2867t⟩
theorem c2867tl_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tl.values = true := by
  decide +kernel
theorem c2867tr_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867tr.values = true := by
  decide +kernel
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 1) c2867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2867tl c2867tr (by decide +kernel) c2867tl_closed c2867tr_closed
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 869593297
noncomputable def c2868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203f70fd30c80c100c0c30f0330c1
noncomputable def c2868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3333fbcfec0cc3f3
noncomputable def c2868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2868tl c2868tr
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2868t⟩
theorem c2868tl_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tl.values = true := by
  decide +kernel
theorem c2868tr_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868tr.values = true := by
  decide +kernel
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 1) c2868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2868tl c2868tr (by decide +kernel) c2868tl_closed c2868tr_closed
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 870073297
noncomputable def c2869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf03333fbcfe0fccc3203f70fd030403030c3c0cc30403e
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2869t⟩
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 1) c2869t.values = true := by
  decide +kernel
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 870233297
noncomputable def c2870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3040fdc3f7c0c00c0c3030300c1
noncomputable def c2870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe03fb0fe33fb033
noncomputable def c2870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2870tl c2870tr
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2870t⟩
theorem c2870tl_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tl.values = true := by
  decide +kernel
theorem c2870tr_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870tr.values = true := by
  decide +kernel
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 1) c2870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2870tl c2870tr (by decide +kernel) c2870tl_closed c2870tr_closed
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 867353337
noncomputable def c2871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0fd00f8cfe3033c0c00c0c3000300c1
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2871t⟩
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 1) c2871t.values = true := by
  decide +kernel
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 8547353357
noncomputable def c2872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff33c0cfc33ccc3cc0cf000c0c300cc0ff0
noncomputable def c2872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccfe3ff83f30ff403e30f4f3d03f433e
noncomputable def c2872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2872tl c2872tr
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2872t⟩
theorem c2872tl_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tl.values = true := by
  decide +kernel
theorem c2872tr_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872tr.values = true := by
  decide +kernel
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2872tl c2872tr (by decide +kernel) c2872tl_closed c2872tr_closed
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 21347353357
noncomputable def c2873tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc3cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c2873tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c13f33fcc0304cccf030f0cfc33ccc
noncomputable def c2873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2873tll c2873tlr
noncomputable def c2873trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0ff4ffd00f80fd30f433d3cf4cfd
noncomputable def c2873trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03cc3f303fc3fe3cf80fe33f8ffe
noncomputable def c2873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2873trl c2873trr
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2873t⟩
theorem c2873tll_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tll.values = true := by
  decide +kernel
theorem c2873tlr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tlr.values = true := by
  decide +kernel
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2873tll c2873tlr (by decide +kernel) c2873tll_closed c2873tlr_closed
theorem c2873trl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873trl.values = true := by
  decide +kernel
theorem c2873trr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873trr.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2873trl c2873trr (by decide +kernel) c2873trl_closed c2873trr_closed
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 8547353377
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cf333ff0f3c0ff0f030f30fcc3c3000c0c300cc0cf0
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f30f3ccfe0cf8f3e3ff8ffd00f8cfd03040fd0ff4c3e
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 21347353377
noncomputable def c2875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc13f33fcc3330c0cf033ccc3fc3cf00fc3c3000c0c3033c3ff0
noncomputable def c2875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3ff0ff80fe33f8ffe0cf803e30f83fd03f4cfd3ff4f3e
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2875t⟩
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tl.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875tr.values = true := by
  decide +kernel
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 1) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 2147353397
noncomputable def c2876tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf0300c100c303030c30c1
noncomputable def c2876tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcfff3303c3f3c0f8cfef3fb3f3
noncomputable def c2876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2876tl c2876tr
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2876t⟩
theorem c2876tl_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tl.values = true := by
  decide +kernel
theorem c2876tr_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876tr.values = true := by
  decide +kernel
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2876tl c2876tr (by decide +kernel) c2876tl_closed c2876tr_closed
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 11107353397
noncomputable def c2877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00f8cfe0fcc0c100c0c30f0300fd
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2877t⟩
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 1) c2877t.values = true := by
  decide +kernel
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 11107353437
noncomputable def c2878tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4d52000ead2e9a800048c04ee000123004580001800000000060135480001809dd20000602a9a800048c
noncomputable def c2878tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3dd236feb90f77e7f9fc04d5236feb90f77b7f9fc04d5e01b7f00f77806dfc04d5edfe7f01357e7f9fc0
noncomputable def c2878tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062064896692) c2878tlll c2878tllr
noncomputable def c2878tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xba6a000da940000003201aa6a000da96e9ae7f94fc01eedfe53f2a9ae7f94fc01ef9fe53f2a9ab7f94fcba6a01b53f007b806d4fc003b9fe7fa0f74ff3fae4003a01b7fa000eb7f9fe8aa6a01b53f2e9ab7f94fc
noncomputable def c2878tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328486284004) c2878tll c2878tlr
noncomputable def c2878trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xba6bfcc1e9807b8db07a6aa6bfcc1e9aa9a8db07a6000800016380007f3ae9eba6a36c1e980000dbfcf5ba6bfcff2f407bff3fcbd01ee36ff2f40020003cadaa6a36ff2f6e9a8dbfcbdaa6bfcff2f40007f3fcf5
noncomputable def c2878trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xf9fe757c009806dd5f000edfe757d354e7f98574d52dfe615cf74b7f98573dd39fe615d354806d85700019fe4e0c0000079993000ffcfef980000dbaece0026000ef980038dbfbe60000dfe4e0cf74806d857
noncomputable def c2878tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33285146534) c2878trl c2878trr
noncomputable def c2878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 84691400357) c2878tl c2878tr
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1fcfc6dfe7f96ff201b40018000), (unpackWindows 10 3 5 0x13b80f7ba6b54d40099ee94d52001c0020000), c2878t⟩
theorem c2878tlll_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tlll.values = true := by
  decide +kernel
theorem c2878tllr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tllr.values = true := by
  decide +kernel
theorem c2878tll_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062064896692) c2878tlll c2878tllr (by decide +kernel) c2878tlll_closed c2878tllr_closed
theorem c2878tlr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tlr.values = true := by
  decide +kernel
theorem c2878tl_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328486284004) c2878tll c2878tlr (by decide +kernel) c2878tll_closed c2878tlr_closed
theorem c2878trl_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878trl.values = true := by
  decide +kernel
theorem c2878trr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878trr.values = true := by
  decide +kernel
theorem c2878tr_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33285146534) c2878trl c2878trr (by decide +kernel) c2878trl_closed c2878trr_closed
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 2) c2878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 84691400357) c2878tl c2878tr (by decide +kernel) c2878tl_closed c2878tr_closed
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 23907353437
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30400fd0cff0f3fcfcff3f03c3c3f3f030000c030303c0f3f0fc
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffffffe00fcc33ff03ff83ffefc3f4003e0c3f8fffe
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 867513457
noncomputable def c2880t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcf0fdc3040fdf00403030c3c3c0307002
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2880t⟩
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 1) c2880t.values = true := by
  decide +kernel
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 867673457
noncomputable def c2881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c30f0f3c01
noncomputable def c2881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfec00803e33f83f3
noncomputable def c2881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2881tl c2881tr
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2881t⟩
theorem c2881tl_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tl.values = true := by
  decide +kernel
theorem c2881tr_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881tr.values = true := by
  decide +kernel
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2881tl c2881tr (by decide +kernel) c2881tl_closed c2881tr_closed
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 867833457
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7c0100c0c30f0f00c1
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfec00803e33f83f3
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 867993457
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3040fdc3f7c0100c0c30f0f00c1
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc03300f8cfef3fb033
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 868473457
noncomputable def c2884t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0fcc0fdc00803e3007c0100c0c30f0f00c1
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2884t⟩
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  decide +kernel
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 869113457
noncomputable def c2885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcfe00f8cfe0fcf0fdc3040fdf00403030c3c3c0307032
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2885t⟩
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 1) c2885t.values = true := by
  decide +kernel
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 869273457
noncomputable def c2886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1c304c0100c0c30f0f3c01
noncomputable def c2886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfec0c803e33f83f3
noncomputable def c2886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2886tl c2886tr
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2886t⟩
theorem c2886tl_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tl.values = true := by
  decide +kernel
theorem c2886tr_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886tr.values = true := by
  decide +kernel
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2886tl c2886tr (by decide +kernel) c2886tl_closed c2886tr_closed
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 869433457
noncomputable def c2887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f7c0100c0c30f0f00c1
noncomputable def c2887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef0c803e33f83f3
noncomputable def c2887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2887tl c2887tr
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2887t⟩
theorem c2887tl_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tl.values = true := by
  decide +kernel
theorem c2887tr_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887tr.values = true := by
  decide +kernel
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2887tl c2887tr (by decide +kernel) c2887tl_closed c2887tr_closed
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 869593457
noncomputable def c2888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3040fdc3f7c0100c0c30f0f00c1
noncomputable def c2888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fccc3300f8cfef3fbc33
noncomputable def c2888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2888tl c2888tr
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2888t⟩
theorem c2888tl_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tl.values = true := by
  decide +kernel
theorem c2888tr_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888tr.values = true := by
  decide +kernel
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2888tl c2888tr (by decide +kernel) c2888tl_closed c2888tr_closed
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 870073457
noncomputable def c2889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f307c0100c0c30f0f00c1
noncomputable def c2889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccfec0c803ec0fbcfe
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2889t⟩
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tl.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889tr.values = true := by
  decide +kernel
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 1) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 867513477
noncomputable def c2890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc304cc1f307c3c00c303030c00c1
noncomputable def c2890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccfef00803ec0fbcfe
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2890t⟩
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tl.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890tr.values = true := by
  decide +kernel
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 1) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 867673477
noncomputable def c2891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c30f0f3001
noncomputable def c2891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef00803e33f83f3
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2891t⟩
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  decide +kernel
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 867833477
noncomputable def c2892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80fdc3f40c100c0c30f0f30c1
noncomputable def c2892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef00803e33f83f3
noncomputable def c2892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c2892tl c2892tr
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2892t⟩
theorem c2892tl_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tl.values = true := by
  decide +kernel
theorem c2892tr_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892tr.values = true := by
  decide +kernel
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c2892tl c2892tr (by decide +kernel) c2892tl_closed c2892tr_closed
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 867993477
noncomputable def c2893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080fdc3f40c100c0c30f0f30c1
noncomputable def c2893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf03300f8cfef3f83f3
noncomputable def c2893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2893tl c2893tr
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2893t⟩
theorem c2893tl_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tl.values = true := by
  decide +kernel
theorem c2893tr_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893tr.values = true := by
  decide +kernel
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2893tl c2893tr (by decide +kernel) c2893tl_closed c2893tr_closed
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 868313477
noncomputable def c2894t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0200f8cfef0f00c100c0c3030f00fd
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2894t⟩
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 1) c2894t.values = true := by
  decide +kernel
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 869273477
noncomputable def c2895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0100c0c30f0f3c01
noncomputable def c2895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcfef0c803e33f83f3
noncomputable def c2895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2895tl c2895tr
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2895t⟩
theorem c2895tl_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tl.values = true := by
  decide +kernel
theorem c2895tr_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895tr.values = true := by
  decide +kernel
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2895tl c2895tr (by decide +kernel) c2895tl_closed c2895tr_closed
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 869433477
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0c803e33f80c100c0c30f0f00fd
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 869593477
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03e33fbc3303040fd00c0c30f0f3c32
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 870233477
noncomputable def c2898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03e33fbcfe03040fd00c0c30f0f3c32
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2898t⟩
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 1) c2898t.values = true := by
  decide +kernel
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 867513497
noncomputable def c2899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4cc1f3040fdf0f00c100c303030c30c1
noncomputable def c2899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfe00fb03e33fbc33
noncomputable def c2899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2899tl c2899tr
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2899t⟩
theorem c2899tl_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tl.values = true := by
  decide +kernel
theorem c2899tr_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899tr.values = true := by
  decide +kernel
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2899tl c2899tr (by decide +kernel) c2899tl_closed c2899tr_closed
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 867673497
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f400100c0c30f0f3001
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfef00803e33fbc33
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 867833497
noncomputable def c2901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203f70fd00080c100c0c30f0f30c1
noncomputable def c2901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3300f8cfef3f83f3
noncomputable def c2901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c2901tl c2901tr
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2901t⟩
theorem c2901tl_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tl.values = true := by
  decide +kernel
theorem c2901tr_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901tr.values = true := by
  decide +kernel
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c2901tl c2901tr (by decide +kernel) c2901tl_closed c2901tr_closed
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 867993497
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0203f70fd30080c100c0c30f0f30c1
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfc3333fbcfec0cc3f3
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 1) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 868313497
noncomputable def c2903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fcfc0200f8cfef0f00c100c0c3030f00fd
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2903t⟩
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 1) c2903t.values = true := by
  decide +kernel
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 869273497
noncomputable def c2904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4c0100c0c30f0f3c01
noncomputable def c2904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcfcfef0c803e33fbc33
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2904t⟩
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  decide +kernel
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 869433497
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03e33fbc3303040fd00c0c30f0f3c32
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 869593497
noncomputable def c2906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc03e33fbc3303040fd00c0c30f0f3c32
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2906t⟩
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  decide +kernel
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 870233497
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330fcc03e33fbcfe03040fd00c0c30f0f3c32
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 867353537
noncomputable def c2908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c0c300fc00fc
noncomputable def c2908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333f83fe3ff803e03043c103f40fe
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2908t⟩
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  decide +kernel
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 867353577
noncomputable def c2909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e33f80c100c0c30f0f00fd
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2909t⟩
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  decide +kernel
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 11107353597
noncomputable def c2910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x307cfcfff0ff000c0c3033c3c3c
noncomputable def c2910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333ccfe0ff403e0cf8ffe
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2910t⟩
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  decide +kernel
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 3491513217
noncomputable def c2911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c0f40fdc3f40c100c0c30c0070c1
noncomputable def c2911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2911tl c2911tr
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2911t⟩
theorem c2911tl_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tl.values = true := by
  decide +kernel
theorem c2911tr_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911tr.values = true := by
  decide +kernel
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2911tl c2911tr (by decide +kernel) c2911tl_closed c2911tr_closed
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 3491673217
noncomputable def c2912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb03d03f70fdc0040c100c0c3000070c1
noncomputable def c2912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2912tl c2912tr
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2912t⟩
theorem c2912tl_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tl.values = true := by
  decide +kernel
theorem c2912tr_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912tr.values = true := by
  decide +kernel
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2912tl c2912tr (by decide +kernel) c2912tl_closed c2912tr_closed
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 3491833217
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c0f40fdc3f40c100c0c30c0070c1
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 3491993217
noncomputable def c2914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc0fdc3f400203070c100c0c30c00703d
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f3f0cccf3f3ccff3
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2914t⟩
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  decide +kernel
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 3492313217
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4cc1f30703dc0040c100c303030c30c1
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcfc0ff3cc3f300fb03e33cf3f3
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 3492473217
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb03d03f70fdc0040c100c0c3000070c1
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 3492633217
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf8c02f00800233f7cfdc0080fdc30703dc00403030c3c3003070fd
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33fc0f333c3cf3fcc3f3cfcccf330fbc3ef3cfff3
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 3492793217
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e00cc0fdc3f400203070c100c0c30c00703d
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff3ffcfc0ff3cc3f330cfc3333cf3f3
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 3493113217
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f40fdc3f40c100c0c30c0070c1
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 3493273217
noncomputable def c2920tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb03d03f70fd30040c100c0c30c0070c1
noncomputable def c2920tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f300f8cf3f3ccff3
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2920t⟩
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tl.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920tr.values = true := by
  decide +kernel
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 1) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 3493433217
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c80fdc3f403203070c100c0c30c00703d
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f300f8cf3f3ccff3
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 3493593217
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf80fdc3f403203070c100c0c30c00703d
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff3f03cccf0fcf3f3f0cccf3f3ccff3
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 3494073217
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f40fdc3f40c100c0c30c0070c1
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcfc0f333f3f333cfcf30fccff3
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 3494393217
noncomputable def c2924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e03cc0fdc3f403203070c100c0c30c00703d
noncomputable def c2924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfcfccff333cfcf30fcfff3
noncomputable def c2924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2924tl c2924tr
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2924t⟩
theorem c2924tl_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tl.values = true := by
  decide +kernel
theorem c2924tr_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tr.values = true := by
  decide +kernel
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2924tl c2924tr (by decide +kernel) c2924tl_closed c2924tr_closed
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 4771353217
noncomputable def c2925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf3fcc3f3cfcfff300f80fdc3f40c100c0c30c30703e
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  decide +kernel
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 8611353257
noncomputable def c2926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c03e0fcc0c100c0c300c300fd
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2926t⟩
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  decide +kernel
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 8611353457
noncomputable def c2927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3040c1c304cc1ccf0f3c00c0c300cf3f3c
noncomputable def c2927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf3fcfff3333c3f3c3f403ec0fb3f3
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2927t⟩
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  decide +kernel
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 16291353217
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc03e0fcfc3d00c0c3003040fd
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 17571353237
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f403ec3f7cc103f4cfdc307c0c0304c3000c3030f0c0cc1
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfcfef0f8cfe0fcfff3
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 17571353297
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e33fbcfdc3f4cfd00f80c1c307c3000c0c30f0300fd
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfff3f33fcfc33c0ccc330fcfff3
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 17571353337
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0300c103f400c00c0c30f0c0c0c
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffcfe00fbc3e33f83f3
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 17571353357
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd00fbc3d03f4cfdf0300c100c0c30f0c0c3d
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0fff0f8cfef3f8cff
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 17571353377
noncomputable def c2933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03f4cfdf3f7c0c00c0c30f0c00c1
noncomputable def c2933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f3f0f8cfef3f8cff
noncomputable def c2933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2933tl c2933tr
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2933t⟩
theorem c2933tl_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tl.values = true := by
  decide +kernel
theorem c2933tr_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tr.values = true := by
  decide +kernel
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2933tl c2933tr (by decide +kernel) c2933tl_closed c2933tr_closed
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 17571353437
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f7c3c00c0c30f0c00c1
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f3f0f8cfef3f8cff
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 17571353497
noncomputable def c2935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03f4cfdf3f7c3c00c0c30f0c00c1
noncomputable def c2935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f333fbcfef0cccff
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  decide +kernel
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 17571353537
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd03043c13ff3cfc0ff3ffc03f0c3cf0f3c3000c0c300fc0cfc
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33ffffe0fcc3ff0ff8cfef3fbc3ef3f403e03f8ffe
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 17571353557
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f7c3c00c0c30f0c00c1
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f3f0f8cfef3f8cff
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 17571353577
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f7c3c00c0c30f0c00c1
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffc3f3f0f8cfef3f8cff
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 17571353597
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03f4cfdf3f7c3c00c0c30f0c00c1
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff33fbcfe0fcfcff
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 21411353457
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f40fc10fff000c13c0f403fc0cff00ff0000c030300c3f00ffc
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff00fcc30ff0cffc003e00ff83ffd0cff4f3fd3fff40ffe
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 2) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 23971353237
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb0c103f70fd3333ccc00c0c30c0300c1
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3cff8ffefffb3f3
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 23971353277
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f80fdc3f403ef3300c100c0c3033330c1
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3fcfff333fc3f3cff8ffefffb3f3
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 23971353437
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1003f4f3fcfc3f033fcfcff3f03c0c3f3f030000c030303c0f0f0fc
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff00fcc30ff0cffc3ffe3fff803fefc3f4003e03ffbfffe
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 23971353457
noncomputable def c2944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc03e0ff83f30307c3d00c0c3033f00fd
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2944t⟩
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  decide +kernel
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 1059353237
noncomputable def c2945tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc030ff000303f000c303030c33f0
noncomputable def c2945tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304fcc03043cc03330cc33333cc
noncomputable def c2945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2945tll c2945tlr
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecff803e0ff73fd03f43c1cf04fc1c3f703e
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2945t⟩
theorem c2945tll_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tll.values = true := by
  decide +kernel
theorem c2945tlr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tlr.values = true := by
  decide +kernel
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2945tll c2945tlr (by decide +kernel) c2945tll_closed c2945tlr_closed
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 1059353257
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f400fd0ff3000c103f0403cc0cf300ff0000c030300c3300fcc
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30c3cc03f30cfcc003e00ff80ffd00ff4c3fd33ff40ffe
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 2) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 1059513277
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb00200f83fd03f70fdcff40fe
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 1059673277
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c100073cc3f300c13330ff030303f000c0c30cfc03cc
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f30ff80fec3fb3fe00f8002c0083fd03f70fdcff703e
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 1059833277
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb00200fb3fdc3f43fd00080fe
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 1059993277
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04fcc0f333cc0304c0ccfc0ff0c3c003030c00f00fc0ccc
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8033c0fb00200f83fd03f70fdcff40fe
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 1060313277
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb00200f83fd03f70fdcff40fe
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 1060473277
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c130073cc3f300c13330ff030303f000c0c30cfc03cc
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb00200f83fd03f70fdcff40fe
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 1060633277
noncomputable def c2953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0f8c0200fb3fdc3f43fdc0080fe
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2953t⟩
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tl.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tr.values = true := by
  decide +kernel
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 1060793277
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04fcc0f333cc03070cc30300cccfc003030c03f03fc0ccc
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c33c0fb00200f83fd03f70fdcff40fe
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 1) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 1061113277
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200f83fd03f70fdcff40fe
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 1061273277
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c130073cc3f300c13330ff030303f000c0c30cfc03cc
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200f83fd03f70fdcff40fe
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 1) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 1061433277
noncomputable def c2957tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccccf3030cccffc3300ccc3330ff033fc33030000c0303003fc03ff0
noncomputable def c2957tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfdc03f43fc1c3f04cfc1cff0400c1c03043fccc3f30cfcccff300fc1
noncomputable def c2957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c2957tll c2957tlr
noncomputable def c2957trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303fe30ff8c0fe000f8c03e00ffb30323c0c8cffd03ff70ffd300cbf032
noncomputable def c2957trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff303fcf0ff333fccc3f30cfcc03f3c3ff8cffec0fcf33f3
noncomputable def c2957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2957trl c2957trr
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30ccc00), c2957t⟩
theorem c2957tll_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tll.values = true := by
  decide +kernel
theorem c2957tlr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tlr.values = true := by
  decide +kernel
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c2957tll c2957tlr (by decide +kernel) c2957tll_closed c2957tlr_closed
theorem c2957trl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957trl.values = true := by
  decide +kernel
theorem c2957trr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957trr.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2957trl c2957trr (by decide +kernel) c2957trl_closed c2957trr_closed
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 1061593277
noncomputable def c2958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf070c10f04fcc0f333cc03070cc30300cccfc003030c03f03fc0ccc
noncomputable def c2958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f3cffb0fe0ff8c33c0fb03200f83fd03f70fdcff40fe
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2958t⟩
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tl.values = true := by
  decide +kernel
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tr.values = true := by
  decide +kernel
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 1061913277
noncomputable def c2959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c1c3043c13f303cccf300c130333f03fc0cf000c0c300fc0ccc
noncomputable def c2959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200f83fd03f70fdcff40fe
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2959t⟩
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tl.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tr.values = true := by
  decide +kernel
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 1062073277
noncomputable def c2960tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c133043c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0fb03200f83fd03f70fdcff40fe
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2960t⟩
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tl.values = true := by
  decide +kernel
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 1062233277
noncomputable def c2961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0f8cf200fb3fdc3f43fdc0c80fe
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2961t⟩
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tl.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tr.values = true := by
  decide +kernel
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 1062393277
noncomputable def c2962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc10f073c103073cc3f330c13330ff030303f000c0c30cfc03cc
noncomputable def c2962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc3fecff83f303f803ec0fb3fdc3f43fdc0cb0fe
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2962t⟩
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tl.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tr.values = true := by
  decide +kernel
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 3619353297
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c9c0000e3400200038a5011353d572000000032010001168c8040448071934011355c64d00000e2d1800000000060004480001800000b8b460004480f55c8
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x899000374722647aadd1c00055716932264001eaec8991ea7abb000838b52380022e2d48e4c9c03d4eb532754f53ad000800012380000071693
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569030821) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x153d407ad57100e2b8b47169eab3d4e001c0018000), (unpackWindows 4 3 5 0x226402240020000), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 2) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569030821) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 4899353297
noncomputable def c2964tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x10e37cd300043806f82c010f34be0b00000deb180000000006000438000180830e000060000025eb180
noncomputable def c2964tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c18000de740003d632010008000de760c3cd2f84c010e97cd3020c3a5f34c0830e01be1300000003201
noncomputable def c2964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2251517015232) c2964tll c2964tlr
noncomputable def c2964trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1bd64cf060df33a63c1897cce980020deb38e3c18f9a5e74002000038e3c180000e3800225eb38e
noncomputable def c2964trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x61e0f9a58fd878000363f21e0f9a58fd8784d2f9b321e001be6cd878006f9b321e134be6cc878000363f
noncomputable def c2964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80934291) c2964trl c2964trr
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 602314653) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x25f31be734bc037a5eb1bd6f9a40018000), (unpackWindows 7 3 5 0xc3c08781e0c830e021c0020000), c2964t⟩
theorem c2964tll_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tll.values = true := by
  decide +kernel
theorem c2964tlr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tlr.values = true := by
  decide +kernel
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2251517015232) c2964tll c2964tlr (by decide +kernel) c2964tll_closed c2964tlr_closed
theorem c2964trl_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964trl.values = true := by
  decide +kernel
theorem c2964trr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964trr.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80934291) c2964trl c2964trr (by decide +kernel) c2964trl_closed c2964trr_closed
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 2) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 602314653) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 16419353297
noncomputable def c2965t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22640036b5c8990007abf2264000df1c0020e2b48e4caa0001ad4002000048e000001c564d32a800069d0001158c805327800038d011201c64b00000000180011200006000000e2b1800000000c80400200038a5
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238ac0018000), (unpackWindows 4 3 5 0x226402240020000), c2965t⟩
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 2) c2965t.values = true := by
  decide +kernel
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 24099353437
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fffc0fff0fffc3cff3f0fc0cff3f3fc0c3f0f03cfc0f3f030000c0303003fc0f0fc
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffff3ff00fccfffeffff833ff03ff8003e00ff8f0fd03f0400fdfc3f43ffe
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 2) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 3619353457
noncomputable def c2967tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc10cff00ffc0fff030fc000c0303003fc003fc
noncomputable def c2967tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff4f0fd00ff4c0fd300f4f03d003f430fd
noncomputable def c2967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2967tll c2967tlr
noncomputable def c2967trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3000f803fe03ff83ffd3cff40ffd33ff4fffd
noncomputable def c2967trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c33cf03f3c30cf0cfcc0ff30ffcc03cf
noncomputable def c2967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2967trl c2967trr
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2967t⟩
theorem c2967tll_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tll.values = true := by
  decide +kernel
theorem c2967tlr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tlr.values = true := by
  decide +kernel
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2967tll c2967tlr (by decide +kernel) c2967tll_closed c2967tlr_closed
theorem c2967trl_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trl.values = true := by
  decide +kernel
theorem c2967trr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967trr.values = true := by
  decide +kernel
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2967trl c2967trr (by decide +kernel) c2967trl_closed c2967trr_closed
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 2) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 10019353457
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccf40f3d3c0f400c103f04033d0cff030fc0f3f003f0000c0303003fc03ffc
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c0cf300fcc3ccf00ff8fffd000f8fcfd003f4f0fd3cff40ffe
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 2) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 11299353457
noncomputable def c2969tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f4f0fd03f043ffc00304f03d0c3f00ff00ffc030f0000c030300cfc033fc
noncomputable def c2969tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c0ff303ff803f30c33c033e03cf8fffd3cff40ffd000f803fe
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2969t⟩
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tl.values = true := by
  decide +kernel
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969tr.values = true := by
  decide +kernel
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 2) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 16419353457
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f400c103f04f03d0c3f033fc000c0303003fc03ffc
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00fcc30ff0cffc03fe3cff4fffd000f80ffe
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 2) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 18979353457
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff4f0fd3cff7f03d03f04f03d003f43ffcfc3f033fc0c3f000300c0c00ff03c3f000c1
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff3cffff0ff0cffff3ff0c3fcf03ffc0fff03300ff80ffe00fccf0ff
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 2) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 21539353457
noncomputable def c2972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f40fc10fff000c13c0f403fc0cff00ff0000c030300c3f00ffc
noncomputable def c2972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff00fcc30ff0cffc003e00ff83ffd0cff4f3fd3fff40ffe
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2972t⟩
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tl.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972tr.values = true := by
  decide +kernel
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 2) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 22819353457
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f400c103f04f03d0c3f033fc000c0303003fc03ffc
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc03f303fcc30ff000f803fe3cff40ffd3fff40ffe
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 2) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 24099353457
noncomputable def c2974tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f400c103f04f03d0c3f033fc000c0303003fc03ffc
noncomputable def c2974tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00fcc30ff0cffc03fe3cff4fffd000f80ffe
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2974t⟩
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tl.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974tr.values = true := by
  decide +kernel
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 2) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 25379353457
noncomputable def c2975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f400c103f04f03d0c3f033fc000c0303003fc03ffc
noncomputable def c2975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc30ff00ffc33ff03ff803f33fff4003e00ff80ff3
noncomputable def c2975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2975tl c2975tr
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2975t⟩
theorem c2975tl_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tl.values = true := by
  decide +kernel
theorem c2975tr_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975tr.values = true := by
  decide +kernel
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 2) c2975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2975tl c2975tr (by decide +kernel) c2975tl_closed c2975tr_closed
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 1059673477
noncomputable def c2976tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc804c4300002017a4c0000805737800048c000000006000458000180000038b460004580719b4
noncomputable def c2976tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c5a4c0020e2d58e22e6000df1a6f480003020008000e2b4862000030249880000c08002000058e
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73019905) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 10 3 5 0x8b9ae6f011737a5e931886498843100020000), c2976t⟩
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tl.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976tr.values = true := by
  decide +kernel
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 2) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73019905) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 1059833477
noncomputable def c2977t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c5a4c0020e2d58e22e6000df1a6f48000302498c0000c09e9300003020008000163800200038ad0000000c80400045a32015cde00012300000000180011600006000000e2d180011601c66d0c630000302
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 9 3 5 0x11735cde022e6f4bd26498c63180020000), c2977t⟩
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977t.values = true := by
  decide +kernel
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 1060313477
noncomputable def c2978tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc80577880126b4011601d6ef1778800048c00000000600045800018000003abc60177880066a4
noncomputable def c2978tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d5e4ef16800094a22ee000e3580020eaf58e0008000eab6f1480003020008000163af16800091a
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059265) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3abc0018000), (unpackWindows 5 3 5 0x11775de2022c0020000), c2978t⟩
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 2) c2978tl.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 2) c2978tr.values = true := by
  decide +kernel
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 2) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059265) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 1061273477
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc804e4380002017a4e0000805737800048c000000006000458000180000038b460004580719b4
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1c5a4c0020e2d58e22e6000df1a6f480003820008000e2b4872000038249c80000e08002000058e
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73019905) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 10 3 5 0x8b9ae6f011737a5e939c8749c843900020000), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 2) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73019905) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 1061433477
noncomputable def c2980t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c5a4c0020e2d58e22e6000df1a6f4800038249ce0000e09e9380003820008000163800200038ad0000000c80400045a32015cde00012300000000180011600006000000e2d180011601c66d0e738000382
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b40018000), (unpackWindows 9 3 5 0x11735cde022e6f4bd2749ce739c0020000), c2980t⟩
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 2) c2980t.values = true := by
  decide +kernel
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 1062233477
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55e32010008000eab6f16800099c011601d6ef000000032015de20001231ad6800099c00000000600045800018000003abc6022d6800099c
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d5e4e2d680076cebc5a001db388bb80038d600083abd63977880076a66b660000e0a2d9800038200080001639ad680076ce
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3235318334338) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xea3abc0018000), (unpackWindows 8 3 5 0x22eebbc6f16c5ad6b5a022c0020000), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 2) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 2) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 2) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3235318334338) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 3619353497
noncomputable def c2982tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4aec0001e7400000032010001368c805358000038d011207e56b00448073ab4000000006000448000180000039b460004480f95d4
noncomputable def c2982tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x895800fb67226a000e13c895800fcdb2256001ed9c00000736934aec0001ef4002000048e000839b523889a8007cc3
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536885669) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x39800f1cda001c0018000), (unpackWindows 5 3 5 0x1135225602240020000), c2982t⟩
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982tl.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982tr.values = true := by
  decide +kernel
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536885669) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 16419353497
noncomputable def c2983t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x22660036b5c8998007abf2266000df1c0020e2b48e4cea0001ad4002000048e000001c564d33a800069d0001158c805337800038d011201c66b00000000180011200006000000e2b1800000000c80400200038a5
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238ac0018000), (unpackWindows 4 3 5 0x226602240020000), c2983t⟩
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 2) c2983t.values = true := by
  decide +kernel
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 1123353237
noncomputable def c2984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc103070c1cf30ccc0f30fcc033300c3030c3000c303000330cc
noncomputable def c2984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f30ff80fec3fb3fe00f83fdcff40fdcf04fc1c3f703e
noncomputable def c2984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2984tl c2984tr
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2984t⟩
theorem c2984tl_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tl.values = true := by
  decide +kernel
theorem c2984tr_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984tr.values = true := by
  decide +kernel
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2984tl c2984tr (by decide +kernel) c2984tl_closed c2984tr_closed
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 1123353257
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff40fc1300f400fd0cf303fcc000c030300c33000c1
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc03f30cfcc0ff300ff80ffe03ff4cffd000f830f3
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 2) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 2) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 2) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 1123353277
noncomputable def c2986tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22c8a5e963c012237a58f22c88de963c012297a58f0048800363c0000000060004380001808b0e00006022c8800363c
noncomputable def c2986tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x645837a5f140020de97c5245837a5f14916000379d000037ac80400025eb2010008000de75916000379d
noncomputable def c2986tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2986tll c2986tlr
noncomputable def c2986trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2458f4be298916006f8a6645801be298916000038e245897a5f1591625e97c500080000e39916000038e
noncomputable def c2986trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b22f4bd2ce2c8806f4b30122f4bd2cc0003d2f593000801be2b80023d2f8ae000001bd64c048806f4b3
noncomputable def c2986tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723956656294) c2986trl c2986trr
noncomputable def c2986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 576624581) c2986tl c2986tr
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 6 3 5 0x22c88091645848b00020000), c2986t⟩
theorem c2986tll_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tll.values = true := by
  decide +kernel
theorem c2986tlr_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tlr.values = true := by
  decide +kernel
theorem c2986tl_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2986tll c2986tlr (by decide +kernel) c2986tll_closed c2986tlr_closed
theorem c2986trl_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986trl.values = true := by
  decide +kernel
theorem c2986trr_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986trr.values = true := by
  decide +kernel
theorem c2986tr_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723956656294) c2986trl c2986trr (by decide +kernel) c2986trl_closed c2986trr_closed
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 2) c2986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 576624581) c2986tl c2986tr (by decide +kernel) c2986tl_closed c2986tr_closed
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 3683353397
noncomputable def c2987t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c003e00ff803f3003040fc1000c030300c33000fd
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2987t⟩
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 2) c2987t.values = true := by
  decide +kernel
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
