import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c892M : Machine 4 := unpackMachine4 22785913427
noncomputable def c892tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f1b996d8acac6ed5b62b2b1b80068acbc6e001a2b2b1b996d8ac0000d9bc4013588000308000000004000448000100000029bc4023788000318
noncomputable def c892tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22010001378880489a80028cc226a65b633089ab56d8cc8de2b6aeed00448053abc4d62032eed237880cbbb44d62b6aeed0044adb3abc
noncomputable def c892tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237253404844) c892tll c892tlr
noncomputable def c892trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b1bb56d5c5bc6ed5b5716b1b996d5c5bc6e65b571489ab56d5c5ac6e0019716f1b80065c5000865b6694002356d9a5226a001971489a996d5c5
noncomputable def c892trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8de2b6adb7d35880cb6df8de2032db7d358adab6df0000b6cde4c04480cb6d7000829bd228002366f48a0000014de4c044adab6d7
noncomputable def c892tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872074) c892trl c892trr
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536881573) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6cc029b66f14ded5b4cb6adab019600180010000), (unpackWindows 8 3 5 0xbc6f58dc89ac6f14d6202240020000), c892t⟩
theorem c892tll_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tll.values = true := by
  decide +kernel
theorem c892tlr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tlr.values = true := by
  decide +kernel
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237253404844) c892tll c892tlr (by decide +kernel) c892tll_closed c892tlr_closed
theorem c892trl_closed : every (GhostNGram.checkLocal c892M c892S 2) c892trl.values = true := by
  decide +kernel
theorem c892trr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892trr.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 2) c892tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872074) c892trl c892trr (by decide +kernel) c892trl_closed c892trr_closed
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 2) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536881573) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 2305913447
noncomputable def c893tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x739c2bc5b308b70af16cc5b9c2bc5b300000af1100000000004026838000100011600004000458057cc4
noncomputable def c893tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x74d0000ae756e9800040973a600010240000002201739c000a7516e700579ec739c015e7b00005e22201
noncomputable def c893tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 598879513044) c893tll c893tlr
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1160155d9d6e7005574f739c0155d3d6e70afb73773a6015e28c8b70afb737739c2bedcdc0000057893000800016280020af158a22f2000ab756e68057dc5739a015f715ce98002add74d00000e096e980578a3
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536882093) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xae2bc40010000), (unpackWindows 9 3 5 0x39d35ba6e7396e7116e0116e9a00020000), c893t⟩
theorem c893tll_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tll.values = true := by
  decide +kernel
theorem c893tlr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tlr.values = true := by
  decide +kernel
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 598879513044) c893tll c893tlr (by decide +kernel) c893tll_closed c893tlr_closed
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 2) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 2) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536882093) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 3585913447
noncomputable def c894tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x433fc03ff03ffc03f0030fc00000300000f0003fc
noncomputable def c894tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd0c3f4f0fd00ff400fd000f4c03d3c0f4c0fd
noncomputable def c894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3841) c894tll c894tlr
noncomputable def c894trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000c803f203fc83ffd3cff40ffd33ff4fffd
noncomputable def c894trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00f3c33cf03f3c3ff300fcc33f303fcc30cf
noncomputable def c894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c894trl c894trr
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c894t⟩
theorem c894tll_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tll.values = true := by
  decide +kernel
theorem c894tlr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tlr.values = true := by
  decide +kernel
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3841) c894tll c894tlr (by decide +kernel) c894tll_closed c894tlr_closed
theorem c894trl_closed : every (GhostNGram.checkLocal c894M c894S 2) c894trl.values = true := by
  decide +kernel
theorem c894trr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894trr.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 2) c894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c894trl c894trr (by decide +kernel) c894trl_closed c894trr_closed
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 6145913447
noncomputable def c895tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4ba8002f9400448057cc4225c002f943c97000be5000002bc44013e48000cac00000000403243800010001120000401de48000cac
noncomputable def c895tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1de4817cf390008000ae94044817cf394f9205f3ce40005e2220177922bc5b93c9c8000201000000088053920002b9d
noncomputable def c895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1367019034340) c895tll c895tlr
noncomputable def c895trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12ef000b4f200082bc522889f000b4f2f27c002d3c93920000382225c05f3d47c97017cf512272000a774002000048a
noncomputable def c895trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3c970057a6f225c000a93d2ea0002a5f0112014dd9d3e48afb7377528000162c0000057893f272015e24dde48afb737
noncomputable def c895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1299764479371) c895trl c895trr
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4163568500165) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x5715e2002c0010000), (unpackWindows 13 3 5 0x25def27c44fbc9ca5d4f25c44b9de4a7c901129c900020000), c895t⟩
theorem c895tll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tll.values = true := by
  decide +kernel
theorem c895tlr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlr.values = true := by
  decide +kernel
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1367019034340) c895tll c895tlr (by decide +kernel) c895tll_closed c895tlr_closed
theorem c895trl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trl.values = true := by
  decide +kernel
theorem c895trr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trr.values = true := by
  decide +kernel
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1299764479371) c895trl c895trr (by decide +kernel) c895trl_closed c895trr_closed
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4163568500165) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 9985913447
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf4000103c0430fc00000300000f003cfc
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c0cf30c33c03f200cf4f33d000c800f3
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 2 3 2 0xc0), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 2) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 12545913447
noncomputable def c897tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x137a109744d4c0042c00976d10010b54e61b440042dd3986d1000000974420000000000008013207000002000042c00000800000039844200
noncomputable def c897tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4de8553984dd137a10025d3746de8400974dd1b7a1000093544de84e6113531b7a139844d4c4de8400024d50010b39844d6c
noncomputable def c897tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 483377252945228) c897tlll c897tllr
noncomputable def c897tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1e84d0025dd457a14c0000202614c80000971d0001000025cb400005d1084014de85d3984dd1b7a174e613740000000021004000061108401
noncomputable def c897tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7a14d774e7985e85309539e6110b6c254e7985e8530000955d7a1355398751442cd74e61d457a135d398751442db0000955d
noncomputable def c897tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73449660095813) c897tlrl c897tlrr
noncomputable def c897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 483378518692724) c897tll c897tlr
noncomputable def c897trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x214de0977613a00010e6112c2a14de0025613a2db78009584e8000400000b0a7a14d874e798442db61d39e618532000001c08000409744b0a
noncomputable def c897trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x11874e60bde8530025d12300010254e60bc000054e6111385378e61d84e8b6de3987613a000000097444c000074e61113
noncomputable def c897trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201064757813562) c897trll c897trlr
noncomputable def c897trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x7a14d539845edb7a100254e4f0042c009539bdb7a139874e376de8425dd38dc010b39874e374de84e61d38dd37a100254e4f
noncomputable def c897trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2db79874e621cb6de5dd3988785379874e621cb6de095398877a14dd39845ec42db74e6117b85378254e621e14de5dd39887
noncomputable def c897trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73509789634939) c897trrl c897trrr
noncomputable def c897tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 342639764786743) c897trl c897trr
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 73509939420769) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0xe61d09775d39854e60009700254e61109745874e5dd38254e000080000), (unpackWindows 10 3 6 0x6de8537a12db7a14de10b6de8530042e14c8000100000), c897t⟩
theorem c897tlll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlll.values = true := by
  decide +kernel
theorem c897tllr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tllr.values = true := by
  decide +kernel
theorem c897tll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 483377252945228) c897tlll c897tllr (by decide +kernel) c897tlll_closed c897tllr_closed
theorem c897tlrl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlrl.values = true := by
  decide +kernel
theorem c897tlrr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlrr.values = true := by
  decide +kernel
theorem c897tlr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73449660095813) c897tlrl c897tlrr (by decide +kernel) c897tlrl_closed c897tlrr_closed
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 483378518692724) c897tll c897tlr (by decide +kernel) c897tll_closed c897tlr_closed
theorem c897trll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trll.values = true := by
  decide +kernel
theorem c897trlr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trlr.values = true := by
  decide +kernel
theorem c897trl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201064757813562) c897trll c897trlr (by decide +kernel) c897trll_closed c897trlr_closed
theorem c897trrl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trrl.values = true := by
  decide +kernel
theorem c897trrr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trrr.values = true := by
  decide +kernel
theorem c897trr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73509789634939) c897trrl c897trrr (by decide +kernel) c897trrl_closed c897trrr_closed
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 342639764786743) c897trl c897trr (by decide +kernel) c897trl_closed c897trr_closed
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 73509939420769) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 15105913447
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf7f00103c07f3fc0cff0f3fc00004f0fcfc0f030fc00f0000000c00330003c0f3f0fc
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcffc33ff3cffcf0fffc3cc30fffc3fc00f3f00c803f2fc3f4f03dfc0f4f0fd000c8f0f3
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 2) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 2) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 16385913447
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30ff3c0f4003200fc8000103c0403c00000030000c3f0003d
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 2) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 18945913447
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f4000103c04003d0c3f0f0fc00000300000f03f0fc
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0fc30ff3c3fc00f3000c803f2fc0ccf03f
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 2) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 2) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 21505913447
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f430fd03c043ffc00004003d0cff030fc00ff003c000000300003f000ffc
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff003cc30ff0cffc003200fc83ffd0cff4f3fd3fff40ff2
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 22785913447
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f4f0fd000040f01000f430fc0cff003c000000300003f003ffc
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff0fffc00f303fcc30ff000c803f23cff40ffd3fff40ff2
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 2) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 2) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 25345913447
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f4f0fd000040f01000f430fc0cff003c000000300003f003ffc
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc30ff00ffc33ff03fc800f33fff4003200fc80ff3
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 2) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 2) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 1051513467
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00e003cc000e000c803f20c038000103c0403c00000030000c3f0003d
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 2) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 1070713467
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fc0fbf03300fc8003d000c8f03e00004f0fcfc3f003c00000030000c3f00f01
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 2) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 1077113467
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e003cc003d000c803f20c3f0000100000300000f000f01
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 2) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 1083513467
noncomputable def c907tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3200fc8000103c04003d0c3f033fc00000300000f003ffc
noncomputable def c907tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0ffe0fff8fffe00ff833fe3c0f830fe3c3f8f3fe
noncomputable def c907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c907tl c907tr
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c907t⟩
theorem c907tl_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tl.values = true := by
  decide +kernel
theorem c907tr_closed : every (GhostNGram.checkLocal c907M c907S 2) c907tr.values = true := by
  decide +kernel
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 2) c907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c907tl c907tr (by decide +kernel) c907tl_closed c907tr_closed
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 16385913487
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00103c04f3fcfcff0000100f0030fc000003000cc00033fc
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fffc3fcf0f3fc3ccf03ff00c803f2f00f7f03d000c800f3
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 2) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 2) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 1093113227
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f403203380010000c0000303c1
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 1093113247
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f403203380010000c0000303c1
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 1093113267
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f403203380010000c0000303c1
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 1093113287
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f300c800e03380c10f0400c0000c00000403d
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
