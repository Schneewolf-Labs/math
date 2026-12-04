import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c892M : Machine 4 := unpackMachine4 7742831227
noncomputable def c892tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x291fdf920eda000fe483b68b8bf92000a00b7e480001fbca87007681f2a24000000004000002e3810000005bca870076c5f2a24
noncomputable def c892tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16fc5d1000ffbf1ab407681fc5d101db17f1744003c70269500000008a040004702281000e0009a5400396fc6ad
noncomputable def c892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019115209345) c892tll c892tlr
noncomputable def c892trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1da0016e98076800048a01dab8e1229a9d800079600000114e0800060453823b520017774ed4ae3fddd3b53c5c7f840005f8b382
noncomputable def c892trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed4ae2f96f000e02de4dc003c7f79373b52003e5bda9df1717fe000efe2e2d807680b74f201db1fdd3c80007171c1f
noncomputable def c892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31858097062) c892trl c892trr
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 133154257) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x5c7ffbf0b7e45fc03f8b8e23fb80b7e2e2b8bc007bf8b000b1c080010000), (unpackWindows 4 3 5 0x1da76a40038000), c892t⟩
theorem c892tll_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tll.values = true := by
  decide +kernel
theorem c892tlr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tlr.values = true := by
  decide +kernel
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019115209345) c892tll c892tlr (by decide +kernel) c892tll_closed c892tlr_closed
theorem c892trl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892trl.values = true := by
  decide +kernel
theorem c892trr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892trr.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31858097062) c892trl c892trr (by decide +kernel) c892trl_closed c892trr_closed
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 133154257) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 7742831247
noncomputable def c893tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7c31fcc40f13c33f0c00003000c30031
noncomputable def c893tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d33f4c3d0fc73f1ffc7c3d
noncomputable def c893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c893tll c893tlr
noncomputable def c893trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e0fc8ff2ffc80f2fff7c32fccbcf2
noncomputable def c893trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c893tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c893trl c893trr
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c893t⟩
theorem c893tll_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tll.values = true := by
  decide +kernel
theorem c893tlr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tlr.values = true := by
  decide +kernel
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c893tll c893tlr (by decide +kernel) c893tll_closed c893tlr_closed
theorem c893trl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893trl.values = true := by
  decide +kernel
theorem c893trr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893trr.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c893trl c893trr (by decide +kernel) c893trl_closed c893trr_closed
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 7742831267
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c33cf3c0f800f200fc8f0fe0c3f7f0310c0f40f0c00000030c000c4f032
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 7742831327
noncomputable def c895tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030c3c30c0c00003000033c0c
noncomputable def c895tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7ff1f0c7f31f3c4c3d
noncomputable def c895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c895tll c895tlr
noncomputable def c895trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0f80f2fff7c32fccbcf2
noncomputable def c895trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff3f8ffefffbccf
noncomputable def c895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c895trl c895trr
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c895t⟩
theorem c895tll_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tll.values = true := by
  decide +kernel
theorem c895tlr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tlr.values = true := by
  decide +kernel
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c895tll c895tlr (by decide +kernel) c895tll_closed c895tlr_closed
theorem c895trl_closed : every (GhostNGram.checkLocal c895M c895S 1) c895trl.values = true := by
  decide +kernel
theorem c895trr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895trr.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 1) c895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c895trl c895trr (by decide +kernel) c895trl_closed c895trr_closed
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 7742831347
noncomputable def c896tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4f0c00003000c33f0c
noncomputable def c896tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7f3df3f7c3dffc403d30f4f3d
noncomputable def c896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c896tll c896tlr
noncomputable def c896trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0f80f2f0c8f32fccbcf2
noncomputable def c896trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccff3f8ffefffbccf
noncomputable def c896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c896trl c896trr
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c896t⟩
theorem c896tll_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tll.values = true := by
  decide +kernel
theorem c896tlr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tlr.values = true := by
  decide +kernel
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c896tll c896tlr (by decide +kernel) c896tll_closed c896tlr_closed
theorem c896trl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896trl.values = true := by
  decide +kernel
theorem c896trr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896trr.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c896trl c896trr (by decide +kernel) c896trl_closed c896trr_closed
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 7742831427
noncomputable def c897tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cff0033c3cf3cc000003003300fc0
noncomputable def c897tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df0f433d3cf7ff1f0c7f31f3c4c3d
noncomputable def c897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c897tll c897tlr
noncomputable def c897trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3c8ff2ffc80f2fff7c32fcc8cf2
noncomputable def c897trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c897trl c897trr
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c897t⟩
theorem c897tll_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tll.values = true := by
  decide +kernel
theorem c897tlr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tlr.values = true := by
  decide +kernel
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c897tll c897tlr (by decide +kernel) c897tll_closed c897tlr_closed
theorem c897trl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897trl.values = true := by
  decide +kernel
theorem c897trr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897trr.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c897trl c897trr (by decide +kernel) c897trl_closed c897trr_closed
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 7742831467
noncomputable def c898tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc4031f0c4f3c00003000cf3f3c
noncomputable def c898tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbcfdfff4f3dffc4c3df0f7f3d
noncomputable def c898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c898tll c898tlr
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf3ffbffef33ccfef0fbf3e3fc80f233cbcf2ffcbcfe
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c898t⟩
theorem c898tll_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tll.values = true := by
  decide +kernel
theorem c898tlr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tlr.values = true := by
  decide +kernel
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c898tll c898tlr (by decide +kernel) c898tll_closed c898tlr_closed
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 7742831527
noncomputable def c899tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3f3c03f0cfc0f0033c00003000300f3c
noncomputable def c899tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc7cf1ffc7c313ff3ffc00c4331
noncomputable def c899tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c899tll c899tlr
noncomputable def c899trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f2f3cbff2fff7c323cf7f3df3f7f32
noncomputable def c899trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3fffe33fbcfe3ff8ccf
noncomputable def c899tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c899trl c899trr
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c899t⟩
theorem c899tll_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tll.values = true := by
  decide +kernel
theorem c899tlr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tlr.values = true := by
  decide +kernel
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c899tll c899tlr (by decide +kernel) c899tll_closed c899tlr_closed
theorem c899trl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899trl.values = true := by
  decide +kernel
theorem c899trr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899trr.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c899trl c899trr (by decide +kernel) c899trl_closed c899trr_closed
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 7742831547
noncomputable def c900tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c31fcc40f13cf3f3c00003000cf0031
noncomputable def c900tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd33f7cfd3ff7f3d30f7c3d3cf40fd
noncomputable def c900tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c900tll c900tlr
noncomputable def c900trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cf83f2fcc80f2f3cbff2
noncomputable def c900trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cff3f8ffefff8ccf
noncomputable def c900tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c900trl c900trr
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tll_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tll.values = true := by
  decide +kernel
theorem c900tlr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tlr.values = true := by
  decide +kernel
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c900tll c900tlr (by decide +kernel) c900tll_closed c900tlr_closed
theorem c900trl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trl.values = true := by
  decide +kernel
theorem c900trr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900trr.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c900trl c900trr (by decide +kernel) c900trl_closed c900trr_closed
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 7742831567
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3b532ac7b84ebf8005ddd3aff58f777400396f25d5000e0009a54003c702695000fdbc9754000000228101d717cabf0ed480002810001dbcaa700000000100000158e040000016f2a9c01d607cabf00004702281
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3aff58be5bc003c7b79373afe003e5bc0004ab1c1f01d71edff297fdcab17f6000e02de4dc003be558ae01da0016e98076d63dba601db58e1228000604538200017954e08076800048a5ff60001e5807580b7fca
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xac7b58e23db80b77cabdbc8b7945f203e52ac6b17800f000b1c080010000), (unpackWindows 5 3 5 0x1d7f01da03ac0038000), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 9022831207
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbffdf0cbf3d0cf4f3df3f4c3df3c7ff10cc400000c7c31fcc7c3d
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333cffefffbccf33fbc3efcf8ff233cbcf2ffcbcfe
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 10686831207
noncomputable def c903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff133c7cf13fc7c31000030000c7f31
noncomputable def c903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c8332fccbcfdf0f4f3dfcf7ffd
noncomputable def c903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c903tll c903tlr
noncomputable def c903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ff8f3effcbc3e0cfbf3e
noncomputable def c903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf030c3c3033fccf
noncomputable def c903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c903trl c903trr
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c903t⟩
theorem c903tll_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tll.values = true := by
  decide +kernel
theorem c903tlr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tlr.values = true := by
  decide +kernel
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c903tll c903tlr (by decide +kernel) c903tll_closed c903tlr_closed
theorem c903trl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trl.values = true := by
  decide +kernel
theorem c903trr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903trr.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c903trl c903trr (by decide +kernel) c903trl_closed c903trr_closed
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 11326831207
noncomputable def c904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1fcc4cf1f3c7c3100003c000c4331
noncomputable def c904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f32fff7c320ccbf3d30f7c3d3cf7cfd
noncomputable def c904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c904tll c904tlr
noncomputable def c904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fefcf8cfef3f833ef3cbff2f0f8f3e
noncomputable def c904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cffff80f30fccccf
noncomputable def c904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c904trl c904trr
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904tll_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tll.values = true := by
  decide +kernel
theorem c904tlr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tlr.values = true := by
  decide +kernel
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c904tll c904tlr (by decide +kernel) c904tll_closed c904tlr_closed
theorem c904trl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trl.values = true := by
  decide +kernel
theorem c904trr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904trr.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c904trl c904trr (by decide +kernel) c904trl_closed c904trr_closed
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 11646831207
noncomputable def c905tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4331fcc7cf10f0003100003000303c31
noncomputable def c905tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f0cbf3203cbcfdf0f4f3dfcf7ffd
noncomputable def c905tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c905tll c905tlr
noncomputable def c905trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff80030c0fcfef0fbf3e33f8ffe
noncomputable def c905trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0ff03c30f3c3cccf
noncomputable def c905tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c905trl c905trr
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c905t⟩
theorem c905tll_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tll.values = true := by
  decide +kernel
theorem c905tlr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tlr.values = true := by
  decide +kernel
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c905tll c905tlr (by decide +kernel) c905tll_closed c905tlr_closed
theorem c905trl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trl.values = true := by
  decide +kernel
theorem c905trr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905trr.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c905trl c905trr (by decide +kernel) c905trl_closed c905trr_closed
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 11966831207
noncomputable def c906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dffc4c3df0f7f310000031f0c7cf1
noncomputable def c906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcf2ffcbf32f3f7ffdf0c80f2
noncomputable def c906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c906tll c906tlr
noncomputable def c906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c303003fffe33fbcfe3ff8003
noncomputable def c906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf0c3cf0ffc3fccf
noncomputable def c906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c906trl c906trr
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906tll_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tll.values = true := by
  decide +kernel
theorem c906tlr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tlr.values = true := by
  decide +kernel
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c906tll c906tlr (by decide +kernel) c906tll_closed c906tlr_closed
theorem c906trl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trl.values = true := by
  decide +kernel
theorem c906trr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906trr.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c906trl c906trr (by decide +kernel) c906trl_closed c906trr_closed
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 12286831207
noncomputable def c907tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f7c31fcc7cf13300fc00000c003c00031
noncomputable def c907tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3203c8c32f0c8f32fcf7cfdf0f433d3cf7ffd
noncomputable def c907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c907tll c907tlr
noncomputable def c907trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ccfcfe3ffbffef0fbf3ef3c8ff2ffc8cfe
noncomputable def c907trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcf3c3ff0f303fc0f0c3cccf
noncomputable def c907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c907trl c907trr
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c907t⟩
theorem c907tll_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tll.values = true := by
  decide +kernel
theorem c907tlr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tlr.values = true := by
  decide +kernel
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c907tll c907tlr (by decide +kernel) c907tll_closed c907tlr_closed
theorem c907trl_closed : every (GhostNGram.checkLocal c907M c907S 1) c907trl.values = true := by
  decide +kernel
theorem c907trr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907trr.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 1) c907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c907trl c907trr (by decide +kernel) c907trl_closed c907trr_closed
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 12606831207
noncomputable def c908tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc7cf1ffc7c3100000c000c4331
noncomputable def c908tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2fcc80f2f3cbffd3cf7f3df3f7c32
noncomputable def c908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c908tll c908tlr
noncomputable def c908trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f00cc333003cffefcf8cfef3fbffe
noncomputable def c908trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf0c3cf0ffc3fccf
noncomputable def c908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c908trl c908trr
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c908t⟩
theorem c908tll_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tll.values = true := by
  decide +kernel
theorem c908tlr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tlr.values = true := by
  decide +kernel
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c908tll c908tlr (by decide +kernel) c908tll_closed c908tlr_closed
theorem c908trl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908trl.values = true := by
  decide +kernel
theorem c908trr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908trr.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c908trl c908trr (by decide +kernel) c908trl_closed c908trr_closed
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 14142831227
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3130f7c3df330031000300c3333031
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfec3c8cf2f3cbcfe
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 14142831247
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03d30f7c3d00c70310000cccf333c31
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff3c8cfe03cb0f233cbcfe
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 14142831287
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4c3200f703d30f4031c0c4ccc0000c00f333c31
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff03f0fff3fff3c8cfe03cb0f233cbcfe
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 14142831327
noncomputable def c912tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3c33f0c3333c0c000000c303030c
noncomputable def c912tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3dffc4c3df0f7f31ff30031f0c7cf1
noncomputable def c912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c912tll c912tlr
noncomputable def c912trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef3cbff2f0fbf32f3f7ffdf0c80f2
noncomputable def c912trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f8ffefffbcff
noncomputable def c912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c912trl c912trr
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c912t⟩
theorem c912tll_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tll.values = true := by
  decide +kernel
theorem c912tlr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tlr.values = true := by
  decide +kernel
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c912tll c912tlr (by decide +kernel) c912tll_closed c912tlr_closed
theorem c912trl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912trl.values = true := by
  decide +kernel
theorem c912trr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912trr.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c912trl c912trr (by decide +kernel) c912trl_closed c912trr_closed
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 14142831347
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf40310000cccf333c31
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3fffcf2f0c80f233c8cfe
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 14142831387
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf7ccc00c7cc00000cc03333c31
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcf3ffcfc3ff33fbcfe03c8cf2f3c833f
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 14142831427
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef0c80f2f3f8c3d00c7c3133f0000f003c3cf3f3c3d
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 14142831447
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3f80f233f83fff0f7c3130f7cfc0000cfc00c7c32
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 14142831467
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbc3130f7cfc0003c3c33f0031
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 14142831487
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3fffcfe03c8cfef0ffc3df0c4c3df3f0000f000cfc00c7c32
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 14142831527
noncomputable def c919tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3f3c00003c0f0f0cfc
noncomputable def c919tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f7cf1f0c4331fcc7ff1
noncomputable def c919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c919tll c919tlr
noncomputable def c919trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ef3cbff2f0fbf32f3f7ffdf0c80f2
noncomputable def c919trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f8ffefffbcff
noncomputable def c919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c919trl c919trr
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c919t⟩
theorem c919tll_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tll.values = true := by
  decide +kernel
theorem c919tlr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tlr.values = true := by
  decide +kernel
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c919tll c919tlr (by decide +kernel) c919tll_closed c919tlr_closed
theorem c919trl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919trl.values = true := by
  decide +kernel
theorem c919trr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919trr.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c919trl c919trr (by decide +kernel) c919trl_closed c919trr_closed
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 14142831547
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef0c80f2f3f8ffd30f43fd00c400033f3cfcf0c7ffd
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 14142831587
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfe03c8cfe0fffc3130f7cfc0000cfc00c7c32
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 15422831207
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f4c3d0000031f0c7c3d
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0f8cfef3fbcff
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 16702831207
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83ff30f7c320000031f0c40f2
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 18046831207
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f8f032003c830fe3c0c7f03100003c000000c4303d
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc03ff0cffcf3ff0c3fcf0fffc00cf03ffc0fff0ff
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 18686831207
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbc3df0cbc310003c0000c4c3d
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3fbc33f0ffcff
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 20542831227
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f833ff0c0f4f032003c80fcc000c400cc00000000c00f33f031
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 20542831247
noncomputable def c927tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc0ff00ffc0fff03f3c00000033c03cf000fc0
noncomputable def c927tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc40031fc0c4ffccfcf300fcc0ff33ffcc
noncomputable def c927tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c927tlll c927tllr
noncomputable def c927tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f7c0fd3c3f7ff3d03cf43f3d3fcf4c0fd
noncomputable def c927tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff4cffdf3ff7f3fd30ff7c3fd3cff40ffd
noncomputable def c927tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c927tlrl c927tlrr
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c927tll c927tlr
noncomputable def c927trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff2fcfc83ff23ffc833f23c0c800f2033c8f3f2
noncomputable def c927trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff833feccff8f0fefc0f830fecc3fbf0fe
noncomputable def c927trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c927trll c927trlr
noncomputable def c927trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ffff0ff00fffc0ffcfffbfffe303fcf0ff
noncomputable def c927trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffffcfff3fffc0fff0cffcf3fffcffccfff
noncomputable def c927trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246783) c927trrl c927trrr
noncomputable def c927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c927trl c927trr
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 6 3 2 0xfcf0fc300), c927t⟩
theorem c927tlll_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlll.values = true := by
  decide +kernel
theorem c927tllr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tllr.values = true := by
  decide +kernel
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c927tlll c927tllr (by decide +kernel) c927tlll_closed c927tllr_closed
theorem c927tlrl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlrl.values = true := by
  decide +kernel
theorem c927tlrr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlrr.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c927tlrl c927tlrr (by decide +kernel) c927tlrl_closed c927tlrr_closed
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927trll_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trll.values = true := by
  decide +kernel
theorem c927trlr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trlr.values = true := by
  decide +kernel
theorem c927trl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c927trll c927trlr (by decide +kernel) c927trll_closed c927trlr_closed
theorem c927trrl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trrl.values = true := by
  decide +kernel
theorem c927trrr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trrr.values = true := by
  decide +kernel
theorem c927trr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246783) c927trrl c927trrr (by decide +kernel) c927trrl_closed c927trrr_closed
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c927trl c927trr (by decide +kernel) c927trl_closed c927trr_closed
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 20542831287
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7fcc00c7c31ff003cc00003c03f00fcc
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd3cf7f3df3f7c3df3c7ff130f433d
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fbc3efcf8cfef3c8ff2fcc80f233cbff2
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccfffff80ffc3ffcff
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 20542831327
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3030c3c33f0c0030c0c00003000f03c0c
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df3c7ff130f4331ff30031f0c7f31
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e03cbcf2ffcbc32fcf7cfdfff7f32
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffe33fbcfe3ff8cff
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 20542831347
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4fcc00003c00f33fcc
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff7f3df3f433dffc4c3df0f4f3d
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c930tll c930tlr
noncomputable def c930trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0fbcf2fcc80f233c8ff2
noncomputable def c930trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f8ffefffbcff
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trl.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930trr.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 20542831427
noncomputable def c931tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cfcf0cfcf3003c00003c00fc03fc0
noncomputable def c931tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcc7cf1ffc7c313ff3ffc00c4331
noncomputable def c931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c931tll c931tlr
noncomputable def c931trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f2f3cbff2fff7c323cf7f3df3f7f32
noncomputable def c931trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffffe33fbcfe3ff8cff
noncomputable def c931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c931trl c931trr
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931tll_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tll.values = true := by
  decide +kernel
theorem c931tlr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tlr.values = true := by
  decide +kernel
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c931tll c931tlr (by decide +kernel) c931tll_closed c931tlr_closed
theorem c931trl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931trl.values = true := by
  decide +kernel
theorem c931trr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931trr.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c931trl c931trr (by decide +kernel) c931trl_closed c931trr_closed
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 20542831447
noncomputable def c932tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc4031f0c4ffc00003c00ff3ffc
noncomputable def c932tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7f3d33f7c3df3c7ff130f4f3d
noncomputable def c932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c932tll c932tlr
noncomputable def c932trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0f80f2fff7c32fccbcf2
noncomputable def c932trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f8ffefffbcff
noncomputable def c932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c932trl c932trr
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c932t⟩
theorem c932tll_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tll.values = true := by
  decide +kernel
theorem c932tlr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tlr.values = true := by
  decide +kernel
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c932tll c932tlr (by decide +kernel) c932tll_closed c932tlr_closed
theorem c932trl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trl.values = true := by
  decide +kernel
theorem c932trr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932trr.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c932trl c932trr (by decide +kernel) c932trl_closed c932trr_closed
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 20542831467
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f4f3dfcf4c3df3c7ff1f0f433100c7c313ff00000f003fcfff3f31
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3ffbffef3fccfef0fbf3ef3cbc32fcc80f2ffcbcfe
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 20542831487
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f4f3dfcf4c3df3c7ff1f0f433100c7c313ff00000f003fcfff3f31
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3ffbffef3fccfef0fbf3ef3cbc32fcc80f2ffcbcfe
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 20542831527
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f4f3dfcf4c3df3c7ff1f0f433100c7c313ff00000f003fcfff3f31
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3ffbffef3fccfef0fbf3ef3cbc32fcc80f2ffcbcfe
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 20542831547
noncomputable def c936tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3100c7c310cc4ffc00003c00ff3ffc
noncomputable def c936tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfcf4cfdf3f7c3d0fc7ff130f4f3d
noncomputable def c936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c936tll c936tlr
noncomputable def c936trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0fcbff2f0f80f2fff7c32fccbcf2
noncomputable def c936trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f8ffefffbcff
noncomputable def c936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c936trl c936trr
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936tll_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tll.values = true := by
  decide +kernel
theorem c936tlr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tlr.values = true := by
  decide +kernel
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c936tll c936tlr (by decide +kernel) c936tll_closed c936tlr_closed
theorem c936trl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936trl.values = true := by
  decide +kernel
theorem c936trr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936trr.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c936trl c936trr (by decide +kernel) c936trl_closed c936trr_closed
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 20542831567
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff3fff833ff3c3f800f203fc8f3fe0fff4303d0cff40031000000ffcfc0c4f032
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 2) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 21822831207
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c83fd3ff7ffd0fc4c3d0000031f0c4cfd
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffef0f8cfef3f8cff
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 23486831207
noncomputable def c939tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7cf1ffc7c31000030000c7f31
noncomputable def c939tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccbffdf0cbcfd3cf7f3d33f4ffd
noncomputable def c939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c939tll c939tlr
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfffff83c3f3fc3fe33fbcfef0fbcf20fcbff2fcf8ffe
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c939t⟩
theorem c939tll_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tll.values = true := by
  decide +kernel
theorem c939tlr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tlr.values = true := by
  decide +kernel
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c939tll c939tlr (by decide +kernel) c939tll_closed c939tlr_closed
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 24126831207
noncomputable def c940tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7f31f3c7c3100003c000c4331
noncomputable def c940tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8ffdfff4cfdf0f4f3dfcf7cfd
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c940tll c940tlr
noncomputable def c940trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33fbff203cbcf20fcbc3e
noncomputable def c940trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ffbffe0fcfcff
noncomputable def c940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c940trl c940trr
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c940t⟩
theorem c940tll_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tll.values = true := by
  decide +kernel
theorem c940tlr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tlr.values = true := by
  decide +kernel
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c940tll c940tlr (by decide +kernel) c940tll_closed c940tlr_closed
theorem c940trl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940trl.values = true := by
  decide +kernel
theorem c940trr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940trr.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c940trl c940trr (by decide +kernel) c940trl_closed c940trr_closed
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 24766831207
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f32fff7c32fcf7c3d3cf7cfdffc7f31f3c40310000300f0c4c3d
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc3c333fc3ff3ff8cfef3fbc3ef3cbff2fcfbffe
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 25406831207
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f3f7ffd3cf4c3df0f7f3df3c4331fcc403100003c0f0c7ff1
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffffe0fcfcfff3fbf3e33fbff203cbcf2f0f8ffe
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 69239527
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c7c31ccf303c0cf0031f3030c033033000003000030003c
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3f00cccef33bf0303c8f3dfcf4c3d3cc7f310cf40ce
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 21838839207
noncomputable def c944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4c31000300000c7c31
noncomputable def c944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8ffdfff4cfd3fc7ff130f7cfd
noncomputable def c944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c944tll c944tlr
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ffcfff0fff0fc0fff3fc03fff3bc030f380ce333bcce3f3b03f
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944tll_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tll.values = true := by
  decide +kernel
theorem c944tlr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tlr.values = true := by
  decide +kernel
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c944tll c944tlr (by decide +kernel) c944tll_closed c944tlr_closed
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 85239227
noncomputable def c945tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc300c0c30300ccc00f0000030000c03f00
noncomputable def c945tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f0c4331ccc70313c33f0c00c4c31
noncomputable def c945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c945tll c945tlr
noncomputable def c945trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2fcf40f2c3cbc3d00f703d30f4f3d
noncomputable def c945trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f00cf03fc0fcce033b0ce3338c03
noncomputable def c945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c945trl c945trr
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tll_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tll.values = true := by
  decide +kernel
theorem c945tlr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tlr.values = true := by
  decide +kernel
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c945tll c945tlr (by decide +kernel) c945tll_closed c945tlr_closed
theorem c945trl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945trl.values = true := by
  decide +kernel
theorem c945trr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945trr.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c945trl c945trr (by decide +kernel) c945trl_closed c945trr_closed
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 85239267
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030c0f400f20c338003100003c00000c30f031
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 2) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 85239287
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300c0c300c0c30000ccc00f0000030000c03f00
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4331ccc4f31c0c4c313c33f0c00c7c31
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec33b0f233cbcf23cf7f3dc0f4c3df0f40f2
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff03030f0c3f00c303f338003300cf03
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 85239327
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc4f0cfc3030c3033c0ccc3000ccc030c0f000000c000c000c0300c
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cf03fc0cc03333bccef00c0f2f0f4f3d00f7c313cc7f3130f40ce
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 85239347
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4f3100c4f0cfc30c310c330c0c0303000003000cc0330c
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30fc03f338c033c0c0f2033bc3d00f4c3d3cf4cce
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 85239367
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c403130c4f0c0c3330cfc30c0c003300ccc00000c000300c303c0c
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0cccef0380cef33800ef0c80f200cbf3130f4f3d30c8c0e
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 85239387
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf031030c7ccc000c30003100c03c30000003c000f3003c0c0
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0cf0030300cfc03003c830ce3ccc4303d0f0f43cce
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 85239427
noncomputable def c952tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf303f00c300cc00c0330000030003000f00
noncomputable def c952tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f31fcf00310cf333c3cf3031
noncomputable def c952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c952tll c952tlr
noncomputable def c952trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbf3d03cb0f20cf733dc0f4c3df0f4f3d
noncomputable def c952trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338c03033b0ce333bc03
noncomputable def c952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c952trl c952trr
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tll_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tll.values = true := by
  decide +kernel
theorem c952tlr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tlr.values = true := by
  decide +kernel
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c952tll c952tlr (by decide +kernel) c952tll_closed c952tlr_closed
theorem c952trl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952trl.values = true := by
  decide +kernel
theorem c952trr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952trr.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c952trl c952trr (by decide +kernel) c952trl_closed c952trr_closed
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 85239447
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc313f0c4033c000c4f03103c03cf0000003c000f3003c3c0
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc033fc0c3cce00f38f0030f0f400f20c3c43cf10c0f430ce
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 2) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 2) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 85239467
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f400313c0c7f0310ccf0f33c00003c00000cf3f33c
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00cf0cefc338f0033c3cbf0f2fc0f400f20c3c830ce
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 85239487
noncomputable def c955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc030c0c0f330000030000c00f00
noncomputable def c955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df0c4f31fcc70313cf3f3c00c4c31
noncomputable def c955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c955tll c955tlr
noncomputable def c955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c8cf2f3cbf3d30f7c3d3cf40f2
noncomputable def c955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c955trl c955trr
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tll_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tll.values = true := by
  decide +kernel
theorem c955tlr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tlr.values = true := by
  decide +kernel
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c955tll c955tlr (by decide +kernel) c955tll_closed c955tlr_closed
theorem c955trl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trl.values = true := by
  decide +kernel
theorem c955trr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trr.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c955trl c955trr (by decide +kernel) c955trl_closed c955trr_closed
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 85239527
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c03f00cc0f3003c0cc000c000030000c030c0
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30fc33f3cfc3cf3f3cc0f033cccf00fc
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16320) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf4f31fcc4c3d30c7c313ff3ffc00c4331
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3f33bc0303c80ce333bf03
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16320) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 85239567
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4f3100c4f3cfcf0c310cf30c0c0f03000003000cc0333c
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f03f30fcce0338ccef00c0f233c8f3d30f7c3dfcf7cf2
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 85239587
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c00f20c338f003000c4f03100003c00000cf0303d
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 88439227
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc330c0c03330000030000c000c0
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4f31fcc4331c0c4c31f0c7331
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c959tll c959tlr
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fccec338ccef00fcf2c3c8cf2fcf433dccf4f3d03c80ce
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 88439247
noncomputable def c960tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f4f0310c0f4003100003c000300330031
noncomputable def c960tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30cf0030c30c30ce30cf400f2303cb30ce
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c960t⟩
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  decide +kernel
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 88439267
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x331c0cc430313c0c7f031f0030003100003c000300330031
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33dfccf7c33d0ccf7333d00cf7033df0cc4303dcc0f4c33d
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf23f3c8ccf2f33c83cf2f03c80cf2003cb00f2303cb0cf2
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c3fc30cf0030c30f30c3cc338f0ce0033b00ce0c33bf0ce
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 88439287
noncomputable def c962tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cc30000cc03330000030000c000c0
noncomputable def c962tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dccc4f31fcc7c3100c703130c4331
noncomputable def c962tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c962tll c962tlr
noncomputable def c962trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c8cf2f3cbf3d0cf733d3cf40f2
noncomputable def c962trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fc0c0c3330fc03333bcce000c303
noncomputable def c962tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c962trl c962trr
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tll_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tll.values = true := by
  decide +kernel
theorem c962tlr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tlr.values = true := by
  decide +kernel
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c962tll c962tlr (by decide +kernel) c962tll_closed c962tlr_closed
theorem c962trl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962trl.values = true := by
  decide +kernel
theorem c962trr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962trr.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c962trl c962trr (by decide +kernel) c962trl_closed c962trr_closed
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 88439327
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3d3cc7f31f0c403130c4331c033300c300c000003000f00330c
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff0333380f20338f3df0f433dfcf7cce
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 88439347
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f3130c7c310cc700ccc333000003000c300031
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fccef00ff0303c80ce0cf4f3dfcf4cce
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 88439367
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3130f433130c7c313cc700ccc333000003000c300031
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f33bc03fc0c0f20338c323cf7f3df0c8cce
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 1) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 88439387
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f3130c7c310cc700ccc333000003000c300031
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3300fc03fc0c0ce333bf3d0cf4f3d03cbcce
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 88439427
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333cc300cc0c0f330000030003000f00
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d3cc7f3100f4331c0c4c31f0c7331
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8f3df0f433dccf7f3d
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc03c338ccef33bc03
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 88439447
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcdc8a06b8780004893c717bb1fb015c5eec7ec00000008a0415c012c7ec3c709bb1fb015c00027ec00000000400f1500001003c7004b1fb015c26ec7ec
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b87a6f7bb18e1f7bdeec63878137bb1ae1e04deec6387a6f7bb101e2000b6a63878009bb1000ecdca2540000b72a9d0000cdcaa76b878009bb1
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939534485) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3c709bdd8f815c26f763e057000258f8f1c013763e057004dd8f800adeecde100000114e0800aa6ecde1002a04b3784078a6ecde101e37bb37840006e45382
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x78dd9bc4b002b766f12c00a805bc4b01e2966f12c00aa59bc4b0000966e5580005d9b95605717bdd8f8003805b946000f766e518078800050b
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1038407923262) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2991410084785) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5d9b4b36016ef7ba6f7026ecdcaf7626ec025800240010000), (unpackWindows 6 3 5 0x15c1e38002a03c40038000), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939534485) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1038407923262) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2991410084785) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 88439467
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c33c00c30c30c33b3032003cb30ce00cf4f0310c0f4c03c00003c000000c4c33d
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0xfcc3300), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 88439487
noncomputable def c970tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c733c00c70c00003000cc0303c
noncomputable def c970tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f4f31f0c4331ccc7f31
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c970tll c970tlr
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff03330fc03f338c033c0f0cef3c80cec3c8f3dfcf40f233c8cce
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c970t⟩
theorem c970tll_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tll.values = true := by
  decide +kernel
theorem c970tlr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tlr.values = true := by
  decide +kernel
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c970tll c970tlr (by decide +kernel) c970tll_closed c970tlr_closed
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 88439527
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3313cc4c31ccf0031f0c4cc0f3033000003000c30303c
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc3f33bc03fc0c0f20338f3d30f433dfcf4cce
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 88439547
noncomputable def c972tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc0f333cc3f30c00003000cc033c0
noncomputable def c972tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf1f3c4f3130c7c310cc7f31
noncomputable def c972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c972tll c972tlr
noncomputable def c972trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3380ce333bf3d30f433d3cf40f2
noncomputable def c972trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff033f3bfcef00ccc3
noncomputable def c972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c972trl c972trr
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c972t⟩
theorem c972tll_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tll.values = true := by
  decide +kernel
theorem c972tlr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tlr.values = true := by
  decide +kernel
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c972tll c972tlr (by decide +kernel) c972tll_closed c972tlr_closed
theorem c972trl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972trl.values = true := by
  decide +kernel
theorem c972trr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972trr.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c972trl c972trr (by decide +kernel) c972trl_closed c972trr_closed
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 88439567
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3130f433130c7c313cc703cccf33000003000c300031
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30fc03333bccefc0ccf2f3cbf3d0cf4f3d03c80ce
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 88439587
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f3130c7c310cc703cccf33000003000c300031
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fccef00ff0303c80ce0cf4f3dfcf4cce
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 2654839207
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3cbf0fd003c830fd0c0f7f03d3c3f4c0f1fc0c400f1f00c40000f000000313c0c7c0f1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30f0cc3cf30ffc03ff0033c03c030ffc33830ce3c338f3f200fc833f2fcfc8f003
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 3934839207
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f003c830ce3c00cf03100003c000000c4303d
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 7774839207
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c7ccc0000c4f031f3003c30000003c00003003c0c0
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c00cfc033cc0c30ce0c0f43c3d003c83cce
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 2) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 9054839207
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c400313c0c40c31f0c03c0c000003c000f3003ccc0
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f3c00cfc033cc0c30ce0c0f43c3d003c83cce
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 11614839207
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc313f0c7ccc0000c4f03100c03c30000003c000f3003c0c0
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c0c033f00cf3030c3383cce0c0f43c3d003c8f003
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 16734839207
noncomputable def c980tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c8f03dfc0f400f23c0c7f03100003c000000c4303d
noncomputable def c980tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccfc033f0ccfcf33ffc338f003fc3c830ce3c33bf003
noncomputable def c980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c980tl c980tr
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c980t⟩
theorem c980tl_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tl.values = true := by
  decide +kernel
theorem c980tr_closed : every (GhostNGram.checkLocal c980M c980S 2) c980tr.values = true := by
  decide +kernel
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c980tl c980tr (by decide +kernel) c980tl_closed c980tr_closed
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 21854839207
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33f3c0fc033f0c33800f200fc8f0030c3f40cf10c0f4003100003c0003c0c43cfd
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 101239527
noncomputable def c982tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0c0f03c0cf00fc0c300cc00003000cc03cc0
noncomputable def c982tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcfcf00fcf0f333c3cf30fc
noncomputable def c982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c982tll c982tlr
noncomputable def c982trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7f3130f433df0c4331fff003130c4f31
noncomputable def c982trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3f3fbc0303c80fe33fbf03
noncomputable def c982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c982trl c982trr
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c982t⟩
theorem c982tll_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tll.values = true := by
  decide +kernel
theorem c982tlr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tlr.values = true := by
  decide +kernel
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c982tll c982tlr (by decide +kernel) c982tll_closed c982tlr_closed
theorem c982trl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982trl.values = true := by
  decide +kernel
theorem c982trr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982trr.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c982trl c982trr (by decide +kernel) c982trl_closed c982trr_closed
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 117239227
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3300ccf00fc0ff000c0c3003000003000cc003c0
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c7fcc00c70310f333cccc300ccc330fcc
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb33d3cf7f3d30f7c3dccc4f31fcc433d
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ff03330fcc333fbcfef3c80fec3fbc03
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
