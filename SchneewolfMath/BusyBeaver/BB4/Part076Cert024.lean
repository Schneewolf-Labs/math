import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def c2332M : Machine 4 := unpackMachine4 3864319467
noncomputable def c2332tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xec7a297d1a3b1ea25f4683c7a897f563b1eea5f4203c7a297f560f1eea5fd58ec7a297d080003cbf6894ec7a0001083b1e800040800000000400f158000100000e000a253b1ea25f420
noncomputable def c2332tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ff52fb9000f2fd9b14f1e8112fb901e2000aab40038052fb93c7bf44bee4f1eff528fc00000008a04f1efd128fc3c7a014a3f0f1e81128fc000ffb4a3f00004bf6281
noncomputable def c2332tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4062747948136) c2332tll c2332tlr
noncomputable def c2332trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8f632fa3b28078cbf6eca8f62000bb280006a5fb1e00312fda4da3d88008eca01e200016280007ec53820001697ce08078cbfaaf58f620022bd63d8cbe8af500000114e080000a5fb1e
noncomputable def c2332trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf1efd15747000ffd55d1c003805574701e2897edd80007ecdc1f3c7a0455d1c0788a5feda01e2897fb6a3d74be895601dc000a55a3d7000895601dd2fea558078ea5feda
noncomputable def c2332tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2463377632970) c2332trl c2332trr
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 132984801) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x352fa25f14bf2fea5fb7f52fda5f448089005297d000200010000), (unpackWindows 5 3 5 0x1e3d8f6203c40038000), c2332t⟩
theorem c2332tll_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tll.values = true := by
  decide +kernel
theorem c2332tlr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tlr.values = true := by
  decide +kernel
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4062747948136) c2332tll c2332tlr (by decide +kernel) c2332tll_closed c2332tlr_closed
theorem c2332trl_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332trl.values = true := by
  decide +kernel
theorem c2332trr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332trr.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2463377632970) c2332trl c2332trr (by decide +kernel) c2332trl_closed c2332trr_closed
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 2) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 132984801) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 3880319467
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3203c8c3130f7c3df0f00310003c0030f3031
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc0f80fe33cbcf200fb0fe
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 3883519467
noncomputable def c2334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3df0f4c32f0f00310003c0030f3031
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c03ec3c8cf2f3cb03e
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2334t⟩
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tl.values = true := by
  decide +kernel
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 3896319467
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd0fff430f103fc4f03d0cff03ffc00003f0000c0f00031
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c0ffe3fff830cf3c3f803fe003c80ff2300f8f3fe
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 2) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 3899519467
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333c03e33cbcf2c0fbc3230f7c3df0f0000f000c3c00c40f2
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 5185919467
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f7c32f0f00310003c0030f3031
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00f33cbcf2000f00f
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 5569919467
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f7c32f0f00310003c0030f3031
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00f33cbcf2000f00f
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 5953919467
noncomputable def c2339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3df0f4c32f0f00310003c0030f3031
noncomputable def c2339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf00cc00fc3c8cf2f3cb00f
noncomputable def c2339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2339tl c2339tr
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2339t⟩
theorem c2339tl_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tl.values = true := by
  decide +kernel
theorem c2339tr_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339tr.values = true := by
  decide +kernel
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2339tl c2339tr (by decide +kernel) c2339tl_closed c2339tr_closed
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 6273919467
noncomputable def c2340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f7c32f0f00310003c0030f3031
noncomputable def c2340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00f33cbcf200cf00f
noncomputable def c2340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2340tl c2340tr
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2340t⟩
theorem c2340tl_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tl.values = true := by
  decide +kernel
theorem c2340tr_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340tr.values = true := by
  decide +kernel
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2340tl c2340tr (by decide +kernel) c2340tl_closed c2340tr_closed
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 7681919467
noncomputable def c2341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c00c7c3c0cf0f3cfc03cc00003c000c00c3c
noncomputable def c2341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf2f3c80cff0cbf32f0f4f3dfcf40f2
noncomputable def c2341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2341tl c2341tr
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2341t⟩
theorem c2341tl_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tl.values = true := by
  decide +kernel
theorem c2341tr_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341tr.values = true := by
  decide +kernel
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2341tl c2341tr (by decide +kernel) c2341tl_closed c2341tr_closed
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 9025919467
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f7c3d00c4f3cfcf0331f0f003c30f3f000003c00f30033c
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0c333cbcf2033cf32fcc8c323cf7f3df0c80f2
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 9089919467
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3dfcf00310cc4c3cf0f3f000003c00f300f3c
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf2030c0cff0cbf320cf4f3dfcf40f2
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 9217919467
noncomputable def c2344tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfcf00310cc4c3cf0f3f000003c00f300f3c
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf003c30f033c0f2f3cbc323cf7f3dfcc80c3
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2344t⟩
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tl.values = true := by
  decide +kernel
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 9345919467
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c3d3cf3f3c00c7cc030f03000003c00fc03c3c
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf2030c0cff0cbf320cf4f3dfcf40f2
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 9409919467
noncomputable def c2346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33130f4f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c2346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf2030c0cff0cbf320cf4f3dfcf40f2
noncomputable def c2346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2346tl c2346tr
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2346t⟩
theorem c2346tl_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tl.values = true := by
  decide +kernel
theorem c2346tr_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346tr.values = true := by
  decide +kernel
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2346tl c2346tr (by decide +kernel) c2346tl_closed c2346tr_closed
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 9473919467
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc4c3d3cf3f3c00c7cc030f3f000003c003303c3c
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3c80c3033c332fccbf3d0cf4f3df0c80f2
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 9537919467
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dfcf00310cc4c3cf0f3f000003c00f300f3c
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf0c0c0c3033c0f2f3cbc323cf7f3dfcc8003
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 9665919467
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33130f4f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf203cc0cff0cbf320cf4f3dfcf40f2
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 9729919467
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33130f4f3cfcf0031f300c3c0003c00fc03c3c
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf203cc0cff0cbf320cf4f3dfcf40f2
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 9857919467
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f4331fcf003100f4c3cf0f3f000003c00f300f3c
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf303cf0f033c0f2f3cbc323cf7f3dfcc80f3
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 10177919467
noncomputable def c2352t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc30cf003c80cf300fccf03d00cf4303c00003f000000c4f032
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2352t⟩
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352t.values = true := by
  decide +kernel
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 10245119467
noncomputable def c2353tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f3c0c00c0f300c000003f00000300c0c0
noncomputable def c2353tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf0333ccccf0c33cfc0f0033cc0cf3c33c
noncomputable def c2353tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c2353tlll c2353tllr
noncomputable def c2353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03cbf032003cbf03dfccc4f03d3c0cb3331f0cc43331c0cc40031c00c4033130cc4f331
noncomputable def c2353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c2353tll c2353tlr
noncomputable def c2353trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c38030ec0c38fcf20f3cb3cf2ff3c8ccf2033cb0cf23c3cbc0f20c3cb30f2fc3cbccf2
noncomputable def c2353trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33f30cf3c33ffccecf338fcce0c33fcccec3338cccefcc38330eccc38f30e033383cce
noncomputable def c2353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246542) c2353trl c2353trr
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2353t⟩
theorem c2353tlll_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tlll.values = true := by
  decide +kernel
theorem c2353tllr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tllr.values = true := by
  decide +kernel
theorem c2353tll_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c2353tlll c2353tllr (by decide +kernel) c2353tlll_closed c2353tllr_closed
theorem c2353tlr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tlr.values = true := by
  decide +kernel
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c2353tll c2353tlr (by decide +kernel) c2353tll_closed c2353tlr_closed
theorem c2353trl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trl.values = true := by
  decide +kernel
theorem c2353trr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trr.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246542) c2353trl c2353trr (by decide +kernel) c2353trl_closed c2353trr_closed
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 10248319467
noncomputable def c2354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0cbf03d3c0cbc0f1003c4c0f13c0f400313c3f3f0fcfc0f00000fc000303c0c3f3c031
noncomputable def c2354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cf0c33cf0cf3cc38030e0cc3bf30e3c038f3f2fcfc803f23c3cbf0f20cfcbf00e
noncomputable def c2354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2354tl c2354tr
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2354t⟩
theorem c2354tl_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tl.values = true := by
  decide +kernel
theorem c2354tr_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354tr.values = true := by
  decide +kernel
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2354tl c2354tr (by decide +kernel) c2354tl_closed c2354tr_closed
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 10251519467
noncomputable def c2355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf3c0c800f200c38003100003f0000c0f0f03d
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2355t⟩
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355t.values = true := by
  decide +kernel
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 10261119467
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc7fcc00c0f03c3cff003f30000003f00003003f0c0
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf003c8030e0c33cfc323f0f4f33d3c0c8f332
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 10264319467
noncomputable def c2357tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4303c0f0f00031fcc03f0c000003f000ff003fcc0
noncomputable def c2357tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf003c8030e0c33cfc323f0f4f33d3c0c8f332
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c2357t⟩
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357tl.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357tr.values = true := by
  decide +kernel
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 2) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 10283519467
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0c8f03dfc0f4f0323c0f3f03c00003f0000c0f00031
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33ff33e0c33cf0cf00cf8333e0c3c8f0f2fc3c8f33e
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 2) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 10293119467
noncomputable def c2359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f03d00cc4f03dff3f03cfc3f3f00031fccf3f03c0ccf00cc000003f0000c0f00cfc
noncomputable def c2359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cffccf8333e3ccf830cfff3c80cf23f3c8f0f2fc0c800f2fc3c8033e
noncomputable def c2359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2359tl c2359tr
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2359t⟩
theorem c2359tl_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tl.values = true := by
  decide +kernel
theorem c2359tr_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359tr.values = true := by
  decide +kernel
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 2) c2359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2359tl c2359tr (by decide +kernel) c2359tl_closed c2359tr_closed
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 10299519467
noncomputable def c2360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc000c430fc0f3f033fcfc0f0333c00003f0000c0f3f33c
noncomputable def c2360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc80cf23f3cbfcf2003c8f0f2fc0f4f032fc0cbf0f2
noncomputable def c2360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2360tll c2360tlr
noncomputable def c2360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcfeff3f8f0fe033f83cfe3ccfbf33e3c0f8033e0ccf830fe
noncomputable def c2360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33ffffe0c33cf0cf03ff83ffe0cff8f3fefcff8fffe
noncomputable def c2360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2360trl c2360trr
noncomputable def c2360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2360tl c2360tr
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2360t⟩
theorem c2360tll_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tll.values = true := by
  decide +kernel
theorem c2360tlr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tlr.values = true := by
  decide +kernel
theorem c2360tl_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2360tll c2360tlr (by decide +kernel) c2360tll_closed c2360tlr_closed
theorem c2360trl_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360trl.values = true := by
  decide +kernel
theorem c2360trr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360trr.values = true := by
  decide +kernel
theorem c2360tr_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2360trl c2360trr (by decide +kernel) c2360trl_closed c2360trr_closed
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2360tl c2360tr (by decide +kernel) c2360tl_closed c2360tr_closed
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 11585919467
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3d30f7c3d00c4f3cfcf033130f00c0f3003000003c00fc03c3c
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0030c0c0f2f0cbf32f3c8c0f
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 11649919467
noncomputable def c2362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33c000c7fc3cfc0f03c3c0ccf3f0c0ff303fc0000003f000fcc00303c
noncomputable def c2362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0c8f3323c0cbf0323f0cbfc3d3ccf7f03d00cc4f03d3f0f7f33d
noncomputable def c2362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c2362tll c2362tlr
noncomputable def c2362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00f0303c300f0300c000f3c03cfcf2ff3cbf0f2003c8f0f2033c80003
noncomputable def c2362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f33ffccf3c33ff0cf0f33cf30ffcc3c030f3f03ffc0f0cc3c30cf
noncomputable def c2362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c2362trl c2362trr
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xfcf0c0), c2362t⟩
theorem c2362tll_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tll.values = true := by
  decide +kernel
theorem c2362tlr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tlr.values = true := by
  decide +kernel
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c2362tll c2362tlr (by decide +kernel) c2362tll_closed c2362tlr_closed
theorem c2362trl_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trl.values = true := by
  decide +kernel
theorem c2362trr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362trr.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c2362trl c2362trr (by decide +kernel) c2362trl_closed c2362trr_closed
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 2) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 11905919467
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf7c32f0f403130f4f3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c00303cbcf20c0fc0f
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 11969919467
noncomputable def c2364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf7c32f0f403130f4f3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c2364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c00303cbcf20c0fc0f
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2364t⟩
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tl.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364tr.values = true := by
  decide +kernel
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 12033919467
noncomputable def c2365tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c2365tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3dfcf003100f7c3d
noncomputable def c2365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2365tll c2365tlr
noncomputable def c2365trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0c0f2f0c8332fccbcf2
noncomputable def c2365trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c2365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2365trl c2365trr
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2365t⟩
theorem c2365tll_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tll.values = true := by
  decide +kernel
theorem c2365tlr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tlr.values = true := by
  decide +kernel
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2365tll c2365tlr (by decide +kernel) c2365tll_closed c2365tlr_closed
theorem c2365trl_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365trl.values = true := by
  decide +kernel
theorem c2365trr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365trr.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2365trl c2365trr (by decide +kernel) c2365trl_closed c2365trr_closed
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 12225919467
noncomputable def c2366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cc0f300f000000c00f003f00
noncomputable def c2366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d3cf3f3c00c4c3d
noncomputable def c2366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2366tll c2366tlr
noncomputable def c2366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33c0cf333cf0ff03c30ffc3c00f0ccc0f3f3cbc32fcc80f200ccc0f
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2366t⟩
theorem c2366tll_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tll.values = true := by
  decide +kernel
theorem c2366tlr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tlr.values = true := by
  decide +kernel
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2366tll c2366tlr (by decide +kernel) c2366tll_closed c2366tlr_closed
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  decide +kernel
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 12353919467
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32fcf4c32f0f403130f4f3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3fc0f0c3ff0f003c0330ccccf2fcc80f2f3c8c0f
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 12545919467
noncomputable def c2368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3df0f4f3d0cc7f3c00c4c3df0f3cc030f3f000003c000300f3c
noncomputable def c2368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3c30f3c3c0cf303c333003fcf2fcc80f200cfc0f
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2368t⟩
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  decide +kernel
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 12673919467
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf7c32f0f403130f4f3d3cf0c3cf0f3f000003c00f303f3c
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0f0c3cf0f033c00f303c03303cbcf20ccfc0f
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 14081919467
noncomputable def c2370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0c80f203fc03130f4c3c0003c00f0f3c3d
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2370t⟩
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  decide +kernel
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 15361919467
noncomputable def c2371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3203c80ff00c4c3d0003c0030f3c3d
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2371t⟩
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  decide +kernel
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 16645119467
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4c32f0c703130c4c3df0f303c30f3c00000300000f0031
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff03fcccef33b0ff0338c0ef038cf203cb0f2f3cb0ce
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 16648319467
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f703130f7c3c0003c0030f0031
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc0e03c8cf2f3cbc0e
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 16661119467
noncomputable def c2374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc0ef0c80f2f03bc3d00c4c3d30f0000f00003cf0f0c32
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2374t⟩
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  decide +kernel
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 16670719467
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbc3d30c80310003c0030f0c3d
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f303bc0e00ffc3f
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 16677119467
noncomputable def c2376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3e03c8c3e03fcc3df0f4c3c0003c0000c7c32
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2376t⟩
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  decide +kernel
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 16680319467
noncomputable def c2377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fccfe30fbc3ef3fbc3230f7c3d00c4000f000c3cf0c40f2
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2377t⟩
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  decide +kernel
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 16683519467
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3e03c8c3e03fcc3df0f4c3c0003c0000c7c32
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 16693119467
noncomputable def c2379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcc3ef0c80f2f0f8c3df3f003103f0000f000c3c33f3c3d
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2379t⟩
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  decide +kernel
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 16699519467
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc8c3df0f7c3233f0ffc0003c0030f0031
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe03fccfff3f83fef0f80fe33f8ffe
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 16702719467
noncomputable def c2381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3e03c8c3e03fcc3df0f4c3c0003c0000c7c32
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2381t⟩
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  decide +kernel
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 18305919467
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30fc0f2f00fc3ff0f403130f4c3c0003c00f0f3c32
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 18369919467
noncomputable def c2383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc0330fc0fff0c8c3df0f4c3c0003c0000c40f2
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2383t⟩
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  decide +kernel
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 18753919467
noncomputable def c2384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ffc3330fc0fff0c8c3df0f4c3c0003c0000c40f2
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2384t⟩
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  decide +kernel
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 19009919467
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0f4cfdf3f40310003c0030f0c3d
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0ccc3ff0fccff
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 20501119467
noncomputable def c2386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff00c3cf0f3cc00003c00fc003c0
noncomputable def c2386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310cc4ffcfcf3cfc0ff3ffc
noncomputable def c2386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2386tll c2386tlr
noncomputable def c2386trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fcbf323cf7f3df0c80f2
noncomputable def c2386trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcfcefc38ccef33bfce
noncomputable def c2386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2386trl c2386trr
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2386t⟩
theorem c2386tll_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tll.values = true := by
  decide +kernel
theorem c2386tlr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tlr.values = true := by
  decide +kernel
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2386tll c2386tlr (by decide +kernel) c2386tll_closed c2386tlr_closed
theorem c2386trl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trl.values = true := by
  decide +kernel
theorem c2386trr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trr.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2386trl c2386trr (by decide +kernel) c2386trl_closed c2386trr_closed
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 20510719467
noncomputable def c2387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf3fc030f3c3c0303cc00003c00fc003c0
noncomputable def c2387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf433130f7c3d3ff3ffc33f3cfc0ff0031
noncomputable def c2387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c2387tll c2387tlr
noncomputable def c2387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef33bc0e3c3bf0ef3cbff2f0cbf3203c8c0e
noncomputable def c2387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccfff0fc33fff3803f30fcf3f
noncomputable def c2387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2387trl c2387trr
noncomputable def c2387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2387tl c2387tr
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2387t⟩
theorem c2387tll_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tll.values = true := by
  decide +kernel
theorem c2387tlr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tlr.values = true := by
  decide +kernel
theorem c2387tl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c2387tll c2387tlr (by decide +kernel) c2387tll_closed c2387tlr_closed
theorem c2387trl_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trl.values = true := by
  decide +kernel
theorem c2387trr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387trr.values = true := by
  decide +kernel
theorem c2387tr_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2387trl c2387trr (by decide +kernel) c2387trl_closed c2387trr_closed
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2387tl c2387tr (by decide +kernel) c2387tl_closed c2387tr_closed
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 20517119467
noncomputable def c2388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fc030f3cc00003c00fc003c0
noncomputable def c2388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310cc4ffcfcf3cfc0ff3ffc
noncomputable def c2388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2388tll c2388tlr
noncomputable def c2388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffe33fbcfefffbc3ef3cbff2fcc8f3dfcf7c3203cbf3e
noncomputable def c2388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2388tl c2388tr
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2388t⟩
theorem c2388tll_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tll.values = true := by
  decide +kernel
theorem c2388tlr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tlr.values = true := by
  decide +kernel
theorem c2388tl_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2388tll c2388tlr (by decide +kernel) c2388tll_closed c2388tlr_closed
theorem c2388tr_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388tr.values = true := by
  decide +kernel
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2388tl c2388tr (by decide +kernel) c2388tl_closed c2388tr_closed
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 20520319467
noncomputable def c2389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3003c00003c00fc03fc0
noncomputable def c2389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f31f3c7ff100c7c310ff0ffcfff0331
noncomputable def c2389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2389tll c2389tlr
noncomputable def c2389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f2f3cbff2fff7c323cf7f3df3f7f32
noncomputable def c2389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffe33fbcfe3ff80ff
noncomputable def c2389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2389trl c2389trr
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2389t⟩
theorem c2389tll_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tll.values = true := by
  decide +kernel
theorem c2389tlr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tlr.values = true := by
  decide +kernel
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2389tll c2389tlr (by decide +kernel) c2389tll_closed c2389tlr_closed
theorem c2389trl_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389trl.values = true := by
  decide +kernel
theorem c2389trr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389trr.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2389trl c2389trr (by decide +kernel) c2389trl_closed c2389trr_closed
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 20523519467
noncomputable def c2390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fc030f3cc00003c00fc003c0
noncomputable def c2390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310cc4ffcfcf3cfc0ff3ffc
noncomputable def c2390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2390tll c2390tlr
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fcffe33fbcfefffbc3ef3cbff2fcc8f3dfcf7c3203cbf3e
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2390t⟩
theorem c2390tll_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tll.values = true := by
  decide +kernel
theorem c2390tlr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tlr.values = true := by
  decide +kernel
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2390tll c2390tlr (by decide +kernel) c2390tll_closed c2390tlr_closed
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 20533119467
noncomputable def c2391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3fc030f3cc00003c00fc003c0
noncomputable def c2391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c43fcfcf0cfcf3f0ffc
noncomputable def c2391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2391tll c2391tlr
noncomputable def c2391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc80f2f3cbc32f0f4f3dfcf7f32
noncomputable def c2391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffefcf8cfef3fbffe
noncomputable def c2391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2391trl c2391trr
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391tll_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tll.values = true := by
  decide +kernel
theorem c2391tlr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tlr.values = true := by
  decide +kernel
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2391tll c2391tlr (by decide +kernel) c2391tll_closed c2391tlr_closed
theorem c2391trl_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391trl.values = true := by
  decide +kernel
theorem c2391trr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391trr.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2391trl c2391trr (by decide +kernel) c2391trl_closed c2391trr_closed
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 20539519467
noncomputable def c2392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c2392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310cc4ffc33f3cfc0ff3ffc
noncomputable def c2392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2392tll c2392tlr
noncomputable def c2392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3c83f2ffcbf323cf7f3df0c80f2
noncomputable def c2392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2392trl c2392trr
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392tll_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tll.values = true := by
  decide +kernel
theorem c2392tlr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tlr.values = true := by
  decide +kernel
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2392tll c2392tlr (by decide +kernel) c2392tll_closed c2392tlr_closed
theorem c2392trl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392trl.values = true := by
  decide +kernel
theorem c2392trr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392trr.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2392trl c2392trr (by decide +kernel) c2392trl_closed c2392trr_closed
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 20542719467
noncomputable def c2393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c2393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f433130f7ffcf3f03fc3ff0031
noncomputable def c2393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2393tll c2393tlr
noncomputable def c2393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfeffcbc3efcf80f2fcf7c32fccbcf2
noncomputable def c2393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ffbffe03ffcff
noncomputable def c2393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2393trl c2393trr
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2393t⟩
theorem c2393tll_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tll.values = true := by
  decide +kernel
theorem c2393tlr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tlr.values = true := by
  decide +kernel
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2393tll c2393tlr (by decide +kernel) c2393tll_closed c2393tlr_closed
theorem c2393trl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393trl.values = true := by
  decide +kernel
theorem c2393trr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393trr.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2393trl c2393trr (by decide +kernel) c2393trl_closed c2393trr_closed
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 21889919467
noncomputable def c2394t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fcf032003c80fc3000c4f03d00003f0000c0f003fd
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2394t⟩
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  decide +kernel
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 22145919467
noncomputable def c2395tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31030c7ffc00c0f03c3c03c03ff0000003f000ff003f3c0
noncomputable def c2395tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc00f203f0c30ff3c0c8fc323f0f4ff3d00ff4ff32
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2395t⟩
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tl.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395tr.values = true := by
  decide +kernel
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 2) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 22273919467
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d0ff00303c000c43cc000003f0000c30033c0
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff003c80cc303f0c033203cf403fd3c0c80f32
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 2) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 22337919467
noncomputable def c2397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03d3f0f4303c0f0f00031ffc03f3c000003f000ff003ffc0
noncomputable def c2397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0f3fc0c0303c0c0fc33fcc800f200ff4f0323f0c80003
noncomputable def c2397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65341) c2397tl c2397tr
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2397t⟩
theorem c2397tl_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tl.values = true := by
  decide +kernel
theorem c2397tr_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397tr.values = true := by
  decide +kernel
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 2) c2397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65341) c2397tl c2397tr (by decide +kernel) c2397tl_closed c2397tr_closed
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 22657919467
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc0ff33c0c800f20c3fcf03d00ff4303c00003f000000c40ffd
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 2) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 22977919467
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fcf032003c80ff3000c4f03d00003f0000c0f003fd
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 2) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 23045119467
noncomputable def c2400tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c03f30fc00f303c0003000f000c3c
noncomputable def c2400tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0f4c32f0cbc3100c703130c4c3d
noncomputable def c2400tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2400tll c2400tlr
noncomputable def c2400trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc338c0ef0380cecfc8ff233cbcf20fcbff2
noncomputable def c2400trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03ff0ff33fcfcef3383cecf3bfce
noncomputable def c2400tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2400trl c2400trr
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2400t⟩
theorem c2400tll_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tll.values = true := by
  decide +kernel
theorem c2400tlr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tlr.values = true := by
  decide +kernel
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2400tll c2400tlr (by decide +kernel) c2400tll_closed c2400tlr_closed
theorem c2400trl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400trl.values = true := by
  decide +kernel
theorem c2400trr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400trr.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2400trl c2400trr (by decide +kernel) c2400trl_closed c2400trr_closed
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 23061119467
noncomputable def c2401tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cff00c3cf0f3f000003c000c03cc0
noncomputable def c2401tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403130f4ffcfcf0cfcf3f3ffc
noncomputable def c2401tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2401tll c2401tlr
noncomputable def c2401trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f2fcf7c32fcc8cf2
noncomputable def c2401trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcfcefc3bcce0f3bfce
noncomputable def c2401tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2401trl c2401trr
noncomputable def c2401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2401tl c2401tr
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2401t⟩
theorem c2401tll_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tll.values = true := by
  decide +kernel
theorem c2401tlr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tlr.values = true := by
  decide +kernel
theorem c2401tl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2401tll c2401tlr (by decide +kernel) c2401tll_closed c2401tlr_closed
theorem c2401trl_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401trl.values = true := by
  decide +kernel
theorem c2401trr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401trr.values = true := by
  decide +kernel
theorem c2401tr_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2401trl c2401trr (by decide +kernel) c2401trl_closed c2401trr_closed
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2401tl c2401tr (by decide +kernel) c2401tl_closed c2401tr_closed
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 23077119467
noncomputable def c2402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c4c3df0f4cfc0003c0030f3cfc
noncomputable def c2402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe0fcbc3e0ffbffe
noncomputable def c2402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2402tl c2402tr
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2402t⟩
theorem c2402tl_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tl.values = true := by
  decide +kernel
theorem c2402tr_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402tr.values = true := by
  decide +kernel
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2402tl c2402tr (by decide +kernel) c2402tl_closed c2402tr_closed
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 23080319467
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff7c32f3f7c3d33f4ffdf0c4ffc00c4c3c0003c0033f0c3d
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc3fe3ff8cfe0fcbc3ef3fbffe
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 23083519467
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230f7c3df0c8cfc0003c0030f0031
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fef0f8cfef3f8ffe
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 1) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
noncomputable def c2405M : Machine 4 := unpackMachine4 23086719467
noncomputable def c2405t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff3c0c800f200ff8003100003f0000c0f0f03d
noncomputable def c2405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2405t⟩
theorem c2405t_closed : every (GhostNGram.checkLocal c2405M c2405S 2) c2405t.values = true := by
  decide +kernel
noncomputable def c2405 : VerifiedNonhalting4 := ⟨c2405M,
  GhostNGram.check_neverHalts c2405M c2405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2405t_closed)⟩
noncomputable def c2406M : Machine 4 := unpackMachine4 23093119467
noncomputable def c2406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3cff00c3cf0f3cc00003c00fc003c0
noncomputable def c2406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310cc4ffc33f3cfc0ff3ffc
noncomputable def c2406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2406tll c2406tlr
noncomputable def c2406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3c83f2ffcbf323cf7f3df0c80f2
noncomputable def c2406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe33fbcfe0ffbffe
noncomputable def c2406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2406trl c2406trr
noncomputable def c2406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2406tl c2406tr
noncomputable def c2406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2406t⟩
theorem c2406tll_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tll.values = true := by
  decide +kernel
theorem c2406tlr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tlr.values = true := by
  decide +kernel
theorem c2406tl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2406tll c2406tlr (by decide +kernel) c2406tll_closed c2406tlr_closed
theorem c2406trl_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406trl.values = true := by
  decide +kernel
theorem c2406trr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406trr.values = true := by
  decide +kernel
theorem c2406tr_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2406trl c2406trr (by decide +kernel) c2406trl_closed c2406trr_closed
theorem c2406t_closed : every (GhostNGram.checkLocal c2406M c2406S 1) c2406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2406tl c2406tr (by decide +kernel) c2406tl_closed c2406tr_closed
noncomputable def c2406 : VerifiedNonhalting4 := ⟨c2406M,
  GhostNGram.check_neverHalts c2406M c2406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2406t_closed)⟩
noncomputable def c2407M : Machine 4 := unpackMachine4 23096319467
noncomputable def c2407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fd000c40ff13c0f433fc00003f0000c0f03ffc
noncomputable def c2407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3cff8fffe0c3fcf0fe3c0c800f203fc803fe
noncomputable def c2407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2407tl c2407tr
noncomputable def c2407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2407t⟩
theorem c2407tl_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tl.values = true := by
  decide +kernel
theorem c2407tr_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407tr.values = true := by
  decide +kernel
theorem c2407t_closed : every (GhostNGram.checkLocal c2407M c2407S 2) c2407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2407tl c2407tr (by decide +kernel) c2407tl_closed c2407tr_closed
noncomputable def c2407 : VerifiedNonhalting4 := ⟨c2407M,
  GhostNGram.check_neverHalts c2407M c2407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2407t_closed)⟩
noncomputable def c2408M : Machine 4 := unpackMachine4 23099519467
noncomputable def c2408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f7c3233f0ffc0003c0030f0031
noncomputable def c2408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fef0f8cfef3f8ffe
noncomputable def c2408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2408tl c2408tr
noncomputable def c2408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2408t⟩
theorem c2408tl_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tl.values = true := by
  decide +kernel
theorem c2408tr_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408tr.values = true := by
  decide +kernel
theorem c2408t_closed : every (GhostNGram.checkLocal c2408M c2408S 1) c2408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2408tl c2408tr (by decide +kernel) c2408tl_closed c2408tr_closed
noncomputable def c2408 : VerifiedNonhalting4 := ⟨c2408M,
  GhostNGram.check_neverHalts c2408M c2408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2408t_closed)⟩
noncomputable def c2409M : Machine 4 := unpackMachine4 24705919467
noncomputable def c2409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x31030c7ffc00c0f03c3c03c03ff0000003f000ff003f3c0
noncomputable def c2409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc0fc30c3fc3cff3f0c8ff323f0f4ff3d3c0c800f2
noncomputable def c2409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c2409tl c2409tr
noncomputable def c2409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2409t⟩
theorem c2409tl_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tl.values = true := by
  decide +kernel
theorem c2409tr_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409tr.values = true := by
  decide +kernel
theorem c2409t_closed : every (GhostNGram.checkLocal c2409M c2409S 2) c2409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c2409tl c2409tr (by decide +kernel) c2409tl_closed c2409tr_closed
noncomputable def c2409 : VerifiedNonhalting4 := ⟨c2409M,
  GhostNGram.check_neverHalts c2409M c2409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2409t_closed)⟩
noncomputable def c2410M : Machine 4 := unpackMachine4 24833919467
noncomputable def c2410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03d0ff00303c000c43cc000003f0000c30033c0
noncomputable def c2410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0330c0fc30c3fc0f3203cf4f03200cc800f2
noncomputable def c2410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c2410tl c2410tr
noncomputable def c2410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2410t⟩
theorem c2410tl_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tl.values = true := by
  decide +kernel
theorem c2410tr_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410tr.values = true := by
  decide +kernel
theorem c2410t_closed : every (GhostNGram.checkLocal c2410M c2410S 2) c2410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c2410tl c2410tr (by decide +kernel) c2410tl_closed c2410tr_closed
noncomputable def c2410 : VerifiedNonhalting4 := ⟨c2410M,
  GhostNGram.check_neverHalts c2410M c2410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2410t_closed)⟩
noncomputable def c2411M : Machine 4 := unpackMachine4 72295487
noncomputable def c2411tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11143e8fa284450000a2f0003be8fa283b50013e8a1114004fa283b50fa3e8a00038002694000f4989a51114000010000000000400ed400001000000fa4c400003804fa28
noncomputable def c2411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1a8889f4ba18a2227d2e862888002ba101da000ae85a888002ba101da27d2e840005262281000027d2674ed451f48cc445147d22f0ed409f48cc00000008a0400051f499d
noncomputable def c2411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173610252476) c2411tll c2411tlr
noncomputable def c2411trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4538200013114e09a8551f47dd8a1427d1f7407551f47dd8a1547d1f7628500027dd01d427d1f7407500027dd6a2347d2e86288d1f4ba16a140009f75a8509f47dd
noncomputable def c2411trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6a22fa3d14e288be8f45301dafa4d02da88804f4538a22013d14d1143e9754601da000102d1140057546000efa5d4d8ed400575463b50fa5d51a288800040b
noncomputable def c2411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939881782) c2411trl c2411trr
noncomputable def c2411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31895538593) c2411tl c2411tr
noncomputable def c2411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa3e827d1f49be8f009f49880010000), (unpackWindows 7 3 5 0x11445a8880ed445076a00038000), c2411t⟩
theorem c2411tll_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tll.values = true := by
  decide +kernel
theorem c2411tlr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tlr.values = true := by
  decide +kernel
theorem c2411tl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173610252476) c2411tll c2411tlr (by decide +kernel) c2411tll_closed c2411tlr_closed
theorem c2411trl_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trl.values = true := by
  decide +kernel
theorem c2411trr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411trr.values = true := by
  decide +kernel
theorem c2411tr_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939881782) c2411trl c2411trr (by decide +kernel) c2411trl_closed c2411trr_closed
theorem c2411t_closed : every (GhostNGram.checkLocal c2411M c2411S 2) c2411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31895538593) c2411tl c2411tr (by decide +kernel) c2411tl_closed c2411tr_closed
noncomputable def c2411 : VerifiedNonhalting4 := ⟨c2411M,
  GhostNGram.check_neverHalts c2411M c2411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2411t_closed)⟩
noncomputable def c2412M : Machine 4 := unpackMachine4 75439487
noncomputable def c2412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c800d30c7c31c037c3c00c4c00000300030f3031
noncomputable def c2412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03f338003c00c0cec33800e33cbcf2c038cce
noncomputable def c2412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2412tl c2412tr
noncomputable def c2412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2412t⟩
theorem c2412tl_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tl.values = true := by
  decide +kernel
theorem c2412tr_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412tr.values = true := by
  decide +kernel
theorem c2412t_closed : every (GhostNGram.checkLocal c2412M c2412S 1) c2412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2412tl c2412tr (by decide +kernel) c2412tl_closed c2412tr_closed
noncomputable def c2412 : VerifiedNonhalting4 := ⟨c2412M,
  GhostNGram.check_neverHalts c2412M c2412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2412t_closed)⟩
noncomputable def c2413M : Machine 4 := unpackMachine4 75495487
noncomputable def c2413tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03cc0300c0c0f0300300000000c000f000000c0
noncomputable def c2413tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c40031c00c4f33ccc0f0333ccccf3f33c
noncomputable def c2413tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2413tlll c2413tllr
noncomputable def c2413tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc7c3310ccc703313c0c7f03100cc4c331
noncomputable def c2413tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c800f2c03c80032fccc4003dc00f70032
noncomputable def c2413tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2413tlrl c2413tlrr
noncomputable def c2413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c2413tll c2413tlr
noncomputable def c2413trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xecf3c8fcf2ff3cbccf2033cb0cf2333c83cf2
noncomputable def c2413trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033bc30e0033b030e3003bc00e00c38c30e
noncomputable def c2413trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c2413trll c2413trlr
noncomputable def c2413trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333380ccec3338f0cef033830cecc33bf0ce
noncomputable def c2413trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30cf0033c30ffcce0f33b3cce3f33b3003
noncomputable def c2413trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c2413trrl c2413trrr
noncomputable def c2413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2413trl c2413trr
noncomputable def c2413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c2413tl c2413tr
noncomputable def c2413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2413t⟩
theorem c2413tlll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlll.values = true := by
  decide +kernel
theorem c2413tllr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tllr.values = true := by
  decide +kernel
theorem c2413tll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2413tlll c2413tllr (by decide +kernel) c2413tlll_closed c2413tllr_closed
theorem c2413tlrl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlrl.values = true := by
  decide +kernel
theorem c2413tlrr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlrr.values = true := by
  decide +kernel
theorem c2413tlr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2413tlrl c2413tlrr (by decide +kernel) c2413tlrl_closed c2413tlrr_closed
theorem c2413tl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c2413tll c2413tlr (by decide +kernel) c2413tll_closed c2413tlr_closed
theorem c2413trll_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trll.values = true := by
  decide +kernel
theorem c2413trlr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trlr.values = true := by
  decide +kernel
theorem c2413trl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c2413trll c2413trlr (by decide +kernel) c2413trll_closed c2413trlr_closed
theorem c2413trrl_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trrl.values = true := by
  decide +kernel
theorem c2413trrr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trrr.values = true := by
  decide +kernel
theorem c2413trr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c2413trrl c2413trrr (by decide +kernel) c2413trrl_closed c2413trrr_closed
theorem c2413tr_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2413trl c2413trr (by decide +kernel) c2413trl_closed c2413trr_closed
theorem c2413t_closed : every (GhostNGram.checkLocal c2413M c2413S 2) c2413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c2413tl c2413tr (by decide +kernel) c2413tl_closed c2413tr_closed
noncomputable def c2413 : VerifiedNonhalting4 := ⟨c2413M,
  GhostNGram.check_neverHalts c2413M c2413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2413t_closed)⟩
noncomputable def c2414M : Machine 4 := unpackMachine4 75519487
noncomputable def c2414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2c0f4032f0c703130c403df0f303c30f0c00000300000f0031
noncomputable def c2414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3030cc03f00f0c333380cec33800e33cbcf2c03bcce
noncomputable def c2414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2414tl c2414tr
noncomputable def c2414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2414t⟩
theorem c2414tl_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tl.values = true := by
  decide +kernel
theorem c2414tr_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414tr.values = true := by
  decide +kernel
theorem c2414t_closed : every (GhostNGram.checkLocal c2414M c2414S 1) c2414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2414tl c2414tr (by decide +kernel) c2414tl_closed c2414tr_closed
noncomputable def c2414 : VerifiedNonhalting4 := ⟨c2414M,
  GhostNGram.check_neverHalts c2414M c2414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2414t_closed)⟩
noncomputable def c2415M : Machine 4 := unpackMachine4 84975487
noncomputable def c2415tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfc030c0c0f330000030000c00f00
noncomputable def c2415tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4c31f0c7f3c0cf333c3cf0031
noncomputable def c2415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2415tll c2415tlr
noncomputable def c2415trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c8cf2f3cbc0d003700d30340f2
noncomputable def c2415trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2415trl c2415trr
noncomputable def c2415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2415tl c2415tr
noncomputable def c2415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2415t⟩
theorem c2415tll_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tll.values = true := by
  decide +kernel
theorem c2415tlr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tlr.values = true := by
  decide +kernel
theorem c2415tl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2415tll c2415tlr (by decide +kernel) c2415tll_closed c2415tlr_closed
theorem c2415trl_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415trl.values = true := by
  decide +kernel
theorem c2415trr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415trr.values = true := by
  decide +kernel
theorem c2415tr_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2415trl c2415trr (by decide +kernel) c2415trl_closed c2415trr_closed
theorem c2415t_closed : every (GhostNGram.checkLocal c2415M c2415S 1) c2415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2415tl c2415tr (by decide +kernel) c2415tl_closed c2415tr_closed
noncomputable def c2415 : VerifiedNonhalting4 := ⟨c2415M,
  GhostNGram.check_neverHalts c2415M c2415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2415t_closed)⟩
noncomputable def c2416M : Machine 4 := unpackMachine4 84983487
noncomputable def c2416tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f30c0c0f0c3ccc00f0000030000c03f00
noncomputable def c2416tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333130c7c310cc4031ccf0f3cfcf3031
noncomputable def c2416tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2416tll c2416tlr
noncomputable def c2416trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c0dfcc400dc037c0d
noncomputable def c2416trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc03c338ccef33bc03
noncomputable def c2416tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2416trl c2416trr
noncomputable def c2416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2416tl c2416tr
noncomputable def c2416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2416t⟩
theorem c2416tll_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tll.values = true := by
  decide +kernel
theorem c2416tlr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tlr.values = true := by
  decide +kernel
theorem c2416tl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2416tll c2416tlr (by decide +kernel) c2416tll_closed c2416tlr_closed
theorem c2416trl_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416trl.values = true := by
  decide +kernel
theorem c2416trr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416trr.values = true := by
  decide +kernel
theorem c2416tr_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2416trl c2416trr (by decide +kernel) c2416trl_closed c2416trr_closed
theorem c2416t_closed : every (GhostNGram.checkLocal c2416M c2416S 1) c2416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2416tl c2416tr (by decide +kernel) c2416tl_closed c2416tr_closed
noncomputable def c2416 : VerifiedNonhalting4 := ⟨c2416M,
  GhostNGram.check_neverHalts c2416M c2416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2416t_closed)⟩
noncomputable def c2417M : Machine 4 := unpackMachine4 84991487
noncomputable def c2417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f3f00c300cc00c0330000030003000f00
noncomputable def c2417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f310034c31f0c4f31fcf00310cf333c3cf3031
noncomputable def c2417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2417tll c2417tlr
noncomputable def c2417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8332ccc80f2cc340323037c0d0c37032
noncomputable def c2417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338c03033b0ce333bc03
noncomputable def c2417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2417trl c2417trr
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2417t⟩
theorem c2417tll_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tll.values = true := by
  decide +kernel
theorem c2417tlr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tlr.values = true := by
  decide +kernel
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2417tll c2417tlr (by decide +kernel) c2417tll_closed c2417tlr_closed
theorem c2417trl_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trl.values = true := by
  decide +kernel
theorem c2417trr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417trr.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2417trl c2417trr (by decide +kernel) c2417trl_closed c2417trr_closed
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 1) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 84999487
noncomputable def c2418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f00c0c30303ccc00f0000030000c03f00
noncomputable def c2418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc7c310cc733100c7031ccf0f3cfcf0c31
noncomputable def c2418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2418tll c2418tlr
noncomputable def c2418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ce3338cf2f3c80cef0340f2003700d30370f2
noncomputable def c2418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f00c303000f003300f303
noncomputable def c2418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2418trl c2418trr
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2418t⟩
theorem c2418tll_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tll.values = true := by
  decide +kernel
theorem c2418tlr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tlr.values = true := by
  decide +kernel
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2418tll c2418tlr (by decide +kernel) c2418tll_closed c2418tlr_closed
theorem c2418trl_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418trl.values = true := by
  decide +kernel
theorem c2418trr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418trr.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2418trl c2418trr (by decide +kernel) c2418trl_closed c2418trr_closed
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 1) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 85015487
noncomputable def c2419tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f00fc030c0f00030000030003003300
noncomputable def c2419tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31fcf0031c0c733c30f3c3c0cf0f3c
noncomputable def c2419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12348) c2419tll c2419tlr
noncomputable def c2419trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf2c034c0d3cc7f310037c0d
noncomputable def c2419trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc03c338ccef33bc03
noncomputable def c2419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2419trl c2419trr
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2419t⟩
theorem c2419tll_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tll.values = true := by
  decide +kernel
theorem c2419tlr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tlr.values = true := by
  decide +kernel
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12348) c2419tll c2419tlr (by decide +kernel) c2419tll_closed c2419tlr_closed
theorem c2419trl_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419trl.values = true := by
  decide +kernel
theorem c2419trr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419trr.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2419trl c2419trr (by decide +kernel) c2419trl_closed c2419trr_closed
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 1) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 85023487
noncomputable def c2420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfc030c0c0f330000030000c00f00
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4c31f0c7f3c0cf333c3cf0031
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2420tll c2420tlr
noncomputable def c2420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c8cf2f3cbc0d003700d30340f2
noncomputable def c2420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2420t⟩
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tll.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tlr.values = true := by
  decide +kernel
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420trl.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420trr.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 1) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 85031487
noncomputable def c2421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3cfc030c000f0300cc00c000003000f000f00
noncomputable def c2421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f310034c31f0c4f31fcf00310cf333c3cf3031
noncomputable def c2421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2421tll c2421tlr
noncomputable def c2421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00ec3c8cf2f3c8c32f0c80323037c0dc0c80f2
noncomputable def c2421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc033c0ff03333bccef0380cec338c03
noncomputable def c2421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2421trl c2421trr
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2421t⟩
theorem c2421tll_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tll.values = true := by
  decide +kernel
theorem c2421tlr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tlr.values = true := by
  decide +kernel
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2421tll c2421tlr (by decide +kernel) c2421tll_closed c2421tlr_closed
theorem c2421trl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421trl.values = true := by
  decide +kernel
theorem c2421trr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421trr.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2421trl c2421trr (by decide +kernel) c2421trl_closed c2421trr_closed
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 85039487
noncomputable def c2422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c0f0300330030c03c300ccc00cc00f3003c00000000c000030000300
noncomputable def c2422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc310f0c73031000c430313c0c43c3c00cf0303cf3300c03c330f0c33c
noncomputable def c2422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52416) c2422tll c2422tlr
noncomputable def c2422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcce3333830ce00338c0cecc3380c0d3303733313f0c433313ccc400f2
noncomputable def c2422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf30c30c3ccc0cf303cc30cf003cf00c3003cf3380003cc00cfc03
noncomputable def c2422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c2422trl c2422trr
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3300), c2422t⟩
theorem c2422tll_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tll.values = true := by
  decide +kernel
theorem c2422tlr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tlr.values = true := by
  decide +kernel
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52416) c2422tll c2422tlr (by decide +kernel) c2422tll_closed c2422tlr_closed
theorem c2422trl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trl.values = true := by
  decide +kernel
theorem c2422trr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trr.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c2422trl c2422trr (by decide +kernel) c2422trl_closed c2422trr_closed
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 85055487
noncomputable def c2423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f0f00fc030c0f00030000030003003300
noncomputable def c2423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c4f3cf0f033cccf3f3c
noncomputable def c2423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c2423tll c2423tlr
noncomputable def c2423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203cb0f233c8c3dfcc403dc0f7c3d
noncomputable def c2423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc33c0ff03330cc03c338ccef33bc03
noncomputable def c2423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2423trl c2423trr
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2423t⟩
theorem c2423tll_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tll.values = true := by
  decide +kernel
theorem c2423tlr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tlr.values = true := by
  decide +kernel
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c2423tll c2423tlr (by decide +kernel) c2423tll_closed c2423tlr_closed
theorem c2423trl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trl.values = true := by
  decide +kernel
theorem c2423trr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trr.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2423trl c2423trr (by decide +kernel) c2423trl_closed c2423trr_closed
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 85063487
noncomputable def c2424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfc030c0c0f330000030000c00f00
noncomputable def c2424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4c31f0c7f3c0cf333c3cf0031
noncomputable def c2424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2424tll c2424tlr
noncomputable def c2424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c8cf2f3cbc3d00f703d30f40f2
noncomputable def c2424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2424trl c2424trr
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2424t⟩
theorem c2424tll_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424tll.values = true := by
  decide +kernel
theorem c2424tlr_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424tlr.values = true := by
  decide +kernel
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2424tll c2424tlr (by decide +kernel) c2424tll_closed c2424tlr_closed
theorem c2424trl_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424trl.values = true := by
  decide +kernel
theorem c2424trr_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424trr.values = true := by
  decide +kernel
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2424trl c2424trr (by decide +kernel) c2424trl_closed c2424trr_closed
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 1) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 85071487
noncomputable def c2425tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303c30f3f00c303cc00c033000003000f000f00
noncomputable def c2425tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3100f4c31f0c4f31fcf00310cf333c3cf3031
noncomputable def c2425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2425tll c2425tlr
noncomputable def c2425trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233c8f32fcc80f2fcf4c3230f7c3d3cf7c32
noncomputable def c2425trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30cf03fc0ccc3f338c03033b0ce333bc03
noncomputable def c2425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2425trl c2425trr
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2425t⟩
theorem c2425tll_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tll.values = true := by
  decide +kernel
theorem c2425tlr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tlr.values = true := by
  decide +kernel
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2425tll c2425tlr (by decide +kernel) c2425tll_closed c2425tlr_closed
theorem c2425trl_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425trl.values = true := by
  decide +kernel
theorem c2425trr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425trr.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2425trl c2425trr (by decide +kernel) c2425trl_closed c2425trr_closed
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 1) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 85079487
noncomputable def c2426tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfc030c0c0f330000030000c00f00
noncomputable def c2426tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4c31f0c7f3c0cf333c3cf0031
noncomputable def c2426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2426tll c2426tlr
noncomputable def c2426trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c8cf2f3cbc3d00f703d30f40f2
noncomputable def c2426trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2426trl c2426trr
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2426t⟩
theorem c2426tll_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tll.values = true := by
  decide +kernel
theorem c2426tlr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tlr.values = true := by
  decide +kernel
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2426tll c2426tlr (by decide +kernel) c2426tll_closed c2426tlr_closed
theorem c2426trl_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426trl.values = true := by
  decide +kernel
theorem c2426trr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426trr.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2426trl c2426trr (by decide +kernel) c2426trl_closed c2426trr_closed
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 1) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 85111487
noncomputable def c2427tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfc030c0c0f330000030000c00f00
noncomputable def c2427tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31c0c4c31f0c7f3c0cf333c3cf0031
noncomputable def c2427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2427tll c2427tlr
noncomputable def c2427trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcec3c8cf2f3cbc3d00f703d30f40f2
noncomputable def c2427trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff03330fc03333bcce300cf03
noncomputable def c2427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c2427trl c2427trr
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2427t⟩
theorem c2427tll_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tll.values = true := by
  decide +kernel
theorem c2427tlr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tlr.values = true := by
  decide +kernel
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2427tll c2427tlr (by decide +kernel) c2427tll_closed c2427tlr_closed
theorem c2427trl_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427trl.values = true := by
  decide +kernel
theorem c2427trr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427trr.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c2427trl c2427trr (by decide +kernel) c2427trl_closed c2427trr_closed
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 1) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part076
