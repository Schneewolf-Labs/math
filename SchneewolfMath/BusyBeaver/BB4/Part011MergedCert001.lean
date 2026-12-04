import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c891M : Machine 4 := unpackMachine4 24065913287
noncomputable def c891tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ad97e640022b65f990117816ce5401deb5b3950117ad6ce540112015f5308978002e5400000000400044800010000002bcc400077816ce54
noncomputable def c891tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x22b5b2ef40020002ba5011205b2ef4003ad6cbbd045eb5ad9c0000000220101de05ad9c0117816b67001deb5ad9c00005e62201
noncomputable def c891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590423832176) c891tll c891tlr
noncomputable def c891trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22d97ca73bf8002d6cd2fe000058b0000015e64c0002d97c9f01120155fa8003ad957f2000800012280020af348a0000cbe6248008ad957f2
noncomputable def c891trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x478b5b2b7c07e016cadf047805b2b7c07e2d6cadf8bf8b5ad6cc0002d97cc73bf805ad6ce2fe016b5b33bf8b5ad6cc89d0002adf
noncomputable def c891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2404644861363) c891trl c891trr
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53449602) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x16cb805715e6b5b00b62d6b02d6002c0010000), (unpackWindows 8 3 5 0x2208bc89780ef0112001c0020000), c891t⟩
theorem c891tll_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tll.values = true := by
  decide +kernel
theorem c891tlr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tlr.values = true := by
  decide +kernel
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590423832176) c891tll c891tlr (by decide +kernel) c891tll_closed c891tlr_closed
theorem c891trl_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trl.values = true := by
  decide +kernel
theorem c891trr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891trr.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 2) c891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2404644861363) c891trl c891trr (by decide +kernel) c891trl_closed c891trr_closed
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 2) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53449602) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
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
noncomputable def c913M : Machine 4 := unpackMachine4 1093113387
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f300c800e03380c10f0400c0000c00000403d
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 1093113427
noncomputable def c914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f403203380010000c0000f03c1
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c914t⟩
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  decide +kernel
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 1093113587
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f403203380010000c0000f03c1
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 1096313207
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03203383c10000c00000403d
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 1099513207
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c800e03383c10000c00000403d
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 2382713207
noncomputable def c918t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c80ce03cc3c10000c00000403d
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c918t⟩
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  decide +kernel
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 3662713207
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c80ce03cc3c10000c00000403d
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 4942713207
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c80ce03cc3c10000c00000403d
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 8782713207
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c80ce03cc3c10000c00000403d
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 10062713207
noncomputable def c922t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf00c80ce03cc3c10000c00000403d
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c922t⟩
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  decide +kernel
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 15182713207
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00c80ce03cc3c10000c00000403d
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 16462713207
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcb3fd3ff4cfdc0f4c3d0ff4fc10f073c1c0040003000001300403d
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff00ff3f33fcc0ff33cc0f3c3cc3ce033b0cecf383f3
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 17742713207
noncomputable def c925tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c100070010000c00f0000c1
noncomputable def c925tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e00c8c3200383fd00f703d30f73fd
noncomputable def c925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c925tll c925tlr
noncomputable def c925trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc033c0cc0f30f3b3ce033b0ce3338fce
noncomputable def c925trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f0fcf3f33fcf03f
noncomputable def c925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c925trl c925trr
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c925t⟩
theorem c925tll_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tll.values = true := by
  decide +kernel
theorem c925tlr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tlr.values = true := by
  decide +kernel
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c925tll c925tlr (by decide +kernel) c925tll_closed c925tlr_closed
theorem c925trl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trl.values = true := by
  decide +kernel
theorem c925trr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trr.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c925trl c925trr (by decide +kernel) c925trl_closed c925trr_closed
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 1109113207
noncomputable def c926t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce03cc03200f433d0cc8cc000043000000c003c003c1
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c926t⟩
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  decide +kernel
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 1112313227
noncomputable def c927tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300ccc330ccc003300c00030003000c0c
noncomputable def c927tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c1cc04f010f04c013f30001c004301
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c927tll c927tlr
noncomputable def c927trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc80f2c3c83f2cff403200f703d0ff7032
noncomputable def c927trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff333cc3f3cfcc0f3c3383cecf3b0f3
noncomputable def c927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c927trl c927trr
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c927t⟩
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tll.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tlr.values = true := by
  decide +kernel
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927trl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927trl.values = true := by
  decide +kernel
theorem c927trr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927trr.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c927trl c927trr (by decide +kernel) c927trl_closed c927trr_closed
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 1112313247
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f403dc0f73c13c043c13f04301000700133300003000c0c3f33301
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0f3cf380f333cf0cecfc80cec3cb3fd00c80f20fc83ce
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 1112313267
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c004ccc0000c003030fcc
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff403dc0f73c1cc04f010f04fc1
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33b3f2c03b0f200cb03203c83f2
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf0f30f3b3ce03cccf3
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 1125113227
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc330c0c033000c0003000300300c
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04c010f040010f333cc3f33001
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c930tll c930tlr
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcf0f3cff80f333cf0fec0c80fecff403dc0f43fd00c83fe
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 1125113247
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc3f4fc10f073c100f4fcc0004c0c0000c003333001
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3c3cccf30fcc3fecff80fecff4032c3f80f3
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 1125113267
noncomputable def c932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303d0ff4fc10f073c100f4fcc0004c0c0000c003333001
noncomputable def c932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fcf0fe0ffb03e00cb03203fb3fe
noncomputable def c932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c932tl c932tr
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c932t⟩
theorem c932tl_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tl.values = true := by
  decide +kernel
theorem c932tr_closed : every (GhostNGram.checkLocal c932M c932S 1) c932tr.values = true := by
  decide +kernel
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c932tl c932tr (by decide +kernel) c932tl_closed c932tr_closed
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 3688313207
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03203f80f30f0403d0000c000004c3d
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 4968313207
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcb3fd3ff4cfdc0f4c3d0ff4fc10f073c1c0040003000001300403d
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cf3fcc3f3cfcc0cfc3cf3fe03cf0fe00f80fe0ff8cf3
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 6248313207
noncomputable def c935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c103070c10f070010000c000004c01
noncomputable def c935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcb3fd3ff4cfd00f703d30f43fd
noncomputable def c935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c935tll c935tlr
noncomputable def c935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cc3fe00f80fec3fb3fe
noncomputable def c935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3c00f0fcf3f33fcc0cf
noncomputable def c935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c935trl c935trr
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c935t⟩
theorem c935tll_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tll.values = true := by
  decide +kernel
theorem c935tlr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tlr.values = true := by
  decide +kernel
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c935tll c935tlr (by decide +kernel) c935tll_closed c935tlr_closed
theorem c935trl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935trl.values = true := by
  decide +kernel
theorem c935trr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935trr.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c935trl c935trr (by decide +kernel) c935trl_closed c935trr_closed
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 8808313207
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0fe03cc0320cf4f3d0cc803d00043c13c0000030003003300c3d
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 11368313207
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf03f80f300c833d3cf433200f40010f04f000000c003300c3d
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 12648313207
noncomputable def c938tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc10c30730c1033040001000003000cc0033001
noncomputable def c938tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303dcff04003d300f40fc100f0433c1ccf043fc1
noncomputable def c938tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c938tlll c938tllr
noncomputable def c938tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfdcc3f40cfd333f73f3d0ccf7333d0fcf430fd
noncomputable def c938tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff4cffd0fff733fd00ff4c3fd0cff40ffd
noncomputable def c938tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212221) c938tlrl c938tlrr
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c938tll c938tlr
noncomputable def c938trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfe33cf800fe303f8c33e300c8c03e00cf80f3e
noncomputable def c938trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccc3333ccccccffe00ff8c3fe03ff80333
noncomputable def c938trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52478) c938trll c938trlr
noncomputable def c938trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30cfcf33f303fcf30f3cfccc00f30c3cc03f3
noncomputable def c938trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc3cf03f3ccccf0033cc0cf0333c03cf
noncomputable def c938trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c938trrl c938trrr
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c938t⟩
theorem c938tlll_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tlll.values = true := by
  decide +kernel
theorem c938tllr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tllr.values = true := by
  decide +kernel
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c938tlll c938tllr (by decide +kernel) c938tlll_closed c938tllr_closed
theorem c938tlrl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tlrl.values = true := by
  decide +kernel
theorem c938tlrr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tlrr.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212221) c938tlrl c938tlrr (by decide +kernel) c938tlrl_closed c938tlrr_closed
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trll_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trll.values = true := by
  decide +kernel
theorem c938trlr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trlr.values = true := by
  decide +kernel
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52478) c938trll c938trlr (by decide +kernel) c938trll_closed c938trlr_closed
theorem c938trrl_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trrl.values = true := by
  decide +kernel
theorem c938trrr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trrr.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c938trrl c938trrr (by decide +kernel) c938trrl_closed c938trrr_closed
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 2) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 2) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 16488313207
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203f80f30f0403d0000c000004c3d
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 17768313207
noncomputable def c940tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73c13f07fc1c007c010000c0000043c1
noncomputable def c940tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbffd00cb0320ff73fdf0f4cfdf3f4ffd
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c940tll c940tlr
noncomputable def c940trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfffe03cf0f30ffb3fec3f8cfef3f8ffe
noncomputable def c940trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcfccff3ffcccff
noncomputable def c940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c940trl c940trr
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c940t⟩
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
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c940trl c940trr (by decide +kernel) c940trl_closed c940trr_closed
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 19048313207
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f8cfdf3f40320f0403d0000c000004c3d
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff03ccc3ff0fccff
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 22888313207
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03203f80f30f0403d0000c000004c3d
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 25448313207
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0fcc0ff0ff803203f80f333f403d30f40010000c000f04ffd
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 3691513207
noncomputable def c944tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00f703d30f40010000c00f0003c1
noncomputable def c944tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8032f0c8ffdc3f43fdcff7ffd
noncomputable def c944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c944tll c944tlr
noncomputable def c944trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3fff80f333cc3fe03f8cfef3f8ffe
noncomputable def c944trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf3fcfff3033fccf
noncomputable def c944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c944trl c944trr
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944tll_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tll.values = true := by
  decide +kernel
theorem c944tlr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tlr.values = true := by
  decide +kernel
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c944tll c944tlr (by decide +kernel) c944tll_closed c944tlr_closed
theorem c944trl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944trl.values = true := by
  decide +kernel
theorem c944trr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944trr.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c944trl c944trr (by decide +kernel) c944trl_closed c944trr_closed
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 4971513207
noncomputable def c945tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3d3f07fc100f70010f07c000000c0000073c1
noncomputable def c945tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbc3200fb03efff40320ff73fd3ff4c32
noncomputable def c945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c945tll c945tlr
noncomputable def c945trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cfffe03cf0f30ffb3fec3f8cfef3f8ffe
noncomputable def c945trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfcfccff3ffccccf
noncomputable def c945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c945trl c945trr
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tll_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tll.values = true := by
  decide +kernel
theorem c945tlr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tlr.values = true := by
  decide +kernel
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c945tll c945tlr (by decide +kernel) c945tll_closed c945tlr_closed
theorem c945trl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945trl.values = true := by
  decide +kernel
theorem c945trr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945trr.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c945trl c945trr (by decide +kernel) c945trl_closed c945trr_closed
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 6251513207
noncomputable def c946tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4fc10f073c1ff070010307c000000c0000070c1
noncomputable def c946tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f80fef0c803e30fbffd00cb3fdf0f43fd3ff4c32
noncomputable def c946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c946tll c946tlr
noncomputable def c946trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cc3f303cf0f333ccffefff83fe33fbcfecff8033
noncomputable def c946trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00f3fcfff3c03cccf
noncomputable def c946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c946trl c946trr
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c946t⟩
theorem c946tll_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tll.values = true := by
  decide +kernel
theorem c946tlr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tlr.values = true := by
  decide +kernel
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c946tll c946tlr (by decide +kernel) c946tll_closed c946tlr_closed
theorem c946trl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946trl.values = true := by
  decide +kernel
theorem c946trr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946trr.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c946trl c946trr (by decide +kernel) c946trl_closed c946trr_closed
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 16491513207
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fc0fef0c8c3e03cfc3d00f4c3d00040003003c000f04032
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 17771513207
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f40010000c00f0003c1
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fc0fef0c8c3ef0f80f3
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 19051513207
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32f0f4cfdf3f43c100f7c000000c000004c3d
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f03fbc3303cc0ff
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 22891513207
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8c3efff43fd3ff403230f43c100f7c000000c000007c3d
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff03ccffefffbcfe03f8cfe0ff83f3
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 24171513207
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e3c0f8f032fc0f40032fc0c803c1000f7f00000000300000004f03d
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3fff0fffcff800f30c3fc03fe0cff8f0fe003f830fefc3f8f3fe
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 25451513207
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e03fbc32f0f403230f83c100f7c000000c000004c3d
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc0f30fccffef3f83fefff80ff
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 3694713207
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fd00cb0fd00f703d0ff43c1cf040010000c00c004fc1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcfccff3303f0f333cf3fec3f83fe03cc3f3
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 4974713207
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032cff4032c3f703d03f43fd3f043c1cf040010000c00c00403d
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf3fcc3f3cfccc0fc3ccc3303cc3fe03fb0fecff8cf3
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 16494713207
noncomputable def c955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc10f073c13f070010000c000007c01
noncomputable def c955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cff4ffdfff7cfdc0f7c3d33f43fd
noncomputable def c955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c955tll c955tlr
noncomputable def c955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c3cccf3f3cf3fe03fb0fe0ff80f3
noncomputable def c955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff3fcfff330ffcff
noncomputable def c955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c955trl c955trr
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tll_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tll.values = true := by
  decide +kernel
theorem c955tlr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tlr.values = true := by
  decide +kernel
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c955tll c955tlr (by decide +kernel) c955tll_closed c955tlr_closed
theorem c955trl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trl.values = true := by
  decide +kernel
theorem c955trr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trr.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c955trl c955trr (by decide +kernel) c955trl_closed c955trr_closed
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 17774713207
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3230fbcfdf0f4cfd00c83c100f7c000000c000004c3d
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc0f330ffcfe03f8cfef0cfc3f
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 1141113227
noncomputable def c957tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3300ccf00cc00f00fc003033003c00c0000030000c030c0
noncomputable def c957tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc010c04001cf30fccc0070cc3330f0c0c3330c03303cc
noncomputable def c957tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c957tll c957tlr
noncomputable def c957trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccb33200c83fdcff70320cf403dc0f73c13c043c13f0733d
noncomputable def c957trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcccf303cf0f30fcf0fe0ffb3f2c3c83f203fb3fe
noncomputable def c957tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c957trl c957trr
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13057) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c957t⟩
theorem c957tll_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tll.values = true := by
  decide +kernel
theorem c957tlr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tlr.values = true := by
  decide +kernel
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c957tll c957tlr (by decide +kernel) c957tll_closed c957tlr_closed
theorem c957trl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trl.values = true := by
  decide +kernel
theorem c957trr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957trr.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c957trl c957trr (by decide +kernel) c957trl_closed c957trr_closed
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13057) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 1141113247
noncomputable def c958tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c3c303c0cf00fc003030c00000c003c00cc0
noncomputable def c958tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100f70c10f073c10c073013f30001c004f01
noncomputable def c958tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c958tll c958tlr
noncomputable def c958trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc833203cb0f20ff73fd0cf733dc3f4032
noncomputable def c958trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcf0f333cc3f30ffb3fe0cf80fec3f80f3
noncomputable def c958tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c958trl c958trr
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c958t⟩
theorem c958tll_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tll.values = true := by
  decide +kernel
theorem c958tlr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tlr.values = true := by
  decide +kernel
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c958tll c958tlr (by decide +kernel) c958tll_closed c958tlr_closed
theorem c958trl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trl.values = true := by
  decide +kernel
theorem c958trr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958trr.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c958trl c958trr (by decide +kernel) c958trl_closed c958trr_closed
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 1141113267
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30fc03030f0c33003c00000c003c033c0
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4fc100f703d3c043c1c004301cc073c1
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c959tll c959tlr
noncomputable def c959trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f2c0f80f2c3c83f2c0c83320ff73fd00cb332
noncomputable def c959trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccf30fcf3f3cff80f303fb0fe0ffb0f3
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trl.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959trr.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 1141113467
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe003cc03f2000f400323c0f8000103c0403c00000030000c3f003c1
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 1147513227
noncomputable def c961tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x730cc3c333f0cc30033c00c0000300000c00030cc
noncomputable def c961tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c1f0f0433c1ccf0703c130007c00100f04c3c1
noncomputable def c961tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196609) c961tll c961tlr
noncomputable def c961trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc8c3f2f0fc833f2c00c803f2000f7003d000cb03f2
noncomputable def c961trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3003cf00f3303ccc0fefcfc800fec03fbc0fe
noncomputable def c961tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c961trl c961trr
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259009) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c961t⟩
theorem c961tll_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tll.values = true := by
  decide +kernel
theorem c961tlr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tlr.values = true := by
  decide +kernel
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196609) c961tll c961tlr (by decide +kernel) c961tll_closed c961tlr_closed
theorem c961trl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trl.values = true := by
  decide +kernel
theorem c961trr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961trr.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c961trl c961trr (by decide +kernel) c961trl_closed c961trr_closed
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259009) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 1147513247
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0f0403dc0f4fcc0000c003330001
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf30fcc0fecff40320fc83fe
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 1147513467
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc83c100f4ffc0000c0033f0001
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccffefffbcfef0f80fe33f83fe
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 1153913227
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0004003dc0007f0cc00004c001cc333c00c0c330300000003000030030f0cc
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccf3f2fcfcb00f30cfc8c3f2f0fc803f2000cb0032c0fcb33f2
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 2) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 2) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 1157113247
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cccf300c83f20f3800100f40cc0000c00333303d
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 1160313247
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f4fcc0000c003330001
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf30fcc3cecff40320fc80f3
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 1163513247
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc0ce0fc800e0f3803dc0f4ccc0000c000004032
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 1173113247
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f4ccc3f300013c00cc00000c000c00fc0
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce03cccf300c8332ccf70fdcff43f2
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1176313247
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc30f3000c803f200f380f01000f430cc00000300000004c03d
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 1179513247
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4fcc000403d3300fc00000c003c00ccc
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce03cccf300c8332ccf70fdcff43f2
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 1189113247
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf333cc0320fc83fe000403d0000c00333303d
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 1205113247
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d303f4000103c04003d0c33033cc00000300003f003fcc
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc00f30c3cc33f303fc803fe33ff4003200fc80ffe
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 1208313247
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f43c100f4fcc0000c003330001
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0f333cc0fecff40320fc83fe
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1211513247
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff303cccf30fcb3fd00c83fec0f400100f4ccc0000c003f330fd
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1214713247
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcc3fe00c83f203cf0fd00f703d3f300003000ccc00073fd
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1157113267
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2c00403dc0f4cccf3300cc0000c00c330001
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3ff380f3c3cc3cecf3800e3fcbff2c038fce
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 1160313267
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcb3fd00cb0fdc0f40fd0ff7001ff30001f3300003000ccc3f3003d
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3c3cccf30fcffcecf38fcec338ff2ffcb00e0f380f3
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 1163513267
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2c0f40320fc8001c004ccc0000c00f33003d
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3ff380f3c3cc3cecf380ce003b00ec338fce
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 1173113267
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83f2c0380010000c00333003d
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 1176313267
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3cc03ce003cc03f2000c8c03230038003d0c0040f010c33000000c003300000004c03d
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 1182713267
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc333c0c0cc3333c0cc3033cc0cc0303f000cc0333000f00000000c0033000cf0033f00
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc32000c8c03230cf40c3d330f4cf3d000f73ccc0000730cccfc3030cc0f330c03d
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c981tll c981tlr
noncomputable def c981trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf380cce3333800ce30c38cf0e30338c00e00fc8c3f2033c8c33233cc8c0f2333c8cc0e
noncomputable def c981trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf3cc3cc3cf3003cc3f33cfccc30f3ccccc03330cccc3c330c0cf3033cf0cc0f33
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trl.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trr.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 1189113267
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc803dc0f4032f3300010000c003333001
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3cff8ffeffcb03e0ffbffe
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 1205113267
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf80f30fc80320ccb03e00f4ccc0004f000000c00330033d
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 1208313267
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc0320fcb03e0004cc10000c00333003d
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 1211513267
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c8cf2c0f700100f4032ff33ccc3f33c0c0000c003330001
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccffefffb0f30ffb03ec3f8ff20fcb3f2ffcb3fe
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 1214713267
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf30fcf3fec3f83fe03cc3f200f40323f300003000ccc000703e
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 2433913287
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f40032f0007000130004003dfc33330cc3c33030000000300000c3300001
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00f303cc00f3c03cfc0f33cfc833f2ccfc8c3f200fcb03f2f0fcbf3f2
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 3713913287
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc803f2c0004003dc00f4f0ccfc33030cc000003000cc3300001
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00fc03ccc0f3f03ccf3f2fcfc833f230fcbc3f2ccfc800f3
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 4993913287
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003200fcb003dc0004003d000c8f0ccfc33030cc000003000cc3300001
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00fc03ccc0f3f03ccf3f2fcfc833f230fcbc3f2ccfc800f3
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 8833913287
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00c83f203cc0010000c00333003d
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 11393913287
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3300ccc0004f000000c00f003f00
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03cf00fcc3c3320cf403230c83f2
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 21633913287
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ff33f0fc80320cc80f300f4ccc0004f000000c00330033d
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part011
noncomputable def c993M : Machine 4 := unpackMachine4 6273913427
noncomputable def c993tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f3f0fcfc0f030fccc3f0303ccc0f0f000000003000fc000f03c
noncomputable def c993tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cbc0f2000c800f2c03cb303d3c0f7003dc0004003d0c0f7f03d
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1) c993tll c993tlr
noncomputable def c993trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03ccc0f3000cf0033003cf33f23cfcbc3f2c0fc8c3f20cfcbf3f2
noncomputable def c993trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cff033c30cfcc33c00cfc033cc00f0003f000ff003cc0cf
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246003) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c993t⟩
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tll.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlr.values = true := by
  decide +kernel
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trl.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trr.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246003) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 8833913427
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cf303c3c3cf0f00fc03c000000c000c00cc0
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0f30cc83f2033cf3dfcf7c3d00f4c3d0cf4032
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 10113913427
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x4301fcf3c3c3cf0cfcf303f003303c000000c003c00c3c
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0f303c83f2033ff3d00c833d30f7c3d3cf4332
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 12673913427
noncomputable def c996tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f0cc0f300f000000c00f003f00
noncomputable def c996tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f40013cf3f3c33f003d
noncomputable def c996tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c996tll c996tlr
noncomputable def c996trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0330ccc0f2fcf40320cc83f2
noncomputable def c996trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0f303fc0f0c3ff0f
noncomputable def c996tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c996trl c996trr
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c996t⟩
theorem c996tll_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tll.values = true := by
  decide +kernel
theorem c996tlr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tlr.values = true := by
  decide +kernel
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c996tll c996tlr (by decide +kernel) c996tll_closed c996tlr_closed
theorem c996trl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996trl.values = true := by
  decide +kernel
theorem c996trr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996trr.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c996trl c996trr (by decide +kernel) c996trl_closed c996trr_closed
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 15233913427
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33fc3f2f0f403203cc03d33f000130f00003003c00f0f0c3d
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 16513913427
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff0fcbc3d00c80f300f4cfc0007c000000c00f0f0c3d
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 21633913427
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc0f00c3c0000c00f003c3c
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3f203cc0fff0f40320c0403d30f40f2
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 1) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 22913913427
noncomputable def c1000tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcd7717c6af375d800aabccd76a7c6af375da9f1abc000ef8df292bba80005280000000040004680001003e6a000142335d800aabc
noncomputable def c1000tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa7c6e7407ca9f1adc01f317c6b700000002201aeeaf8bf7100038057ccc3e6a053f712bba814fdc43e6af8bf71007c8002adc
noncomputable def c1000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3804743277244) c1000tll c1000tlr
noncomputable def c1000trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd7717c5f5775da9f17d501f317c5f5735dc5f17d5dd760029f5407ca9f17d50008000aed407c800a7d5cd760029f5735da9f17d5
noncomputable def c1000trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaeeaf8be3bcf9a814f8efaeea053e3bcf9abe2f8ef0000015e64c003814f8e700002bcce08002000068a0000f8dd20c003be2f8e7
noncomputable def c1000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74355586) c1000trl c1000trr
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73341853) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e3700af17c54f8be2f029e00280010000), (unpackWindows 8 3 5 0xdd779aec07cd7753e6a001c0020000), c1000t⟩
theorem c1000tll_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tll.values = true := by
  decide +kernel
theorem c1000tlr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tlr.values = true := by
  decide +kernel
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3804743277244) c1000tll c1000tlr (by decide +kernel) c1000tll_closed c1000tlr_closed
theorem c1000trl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000trl.values = true := by
  decide +kernel
theorem c1000trr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000trr.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74355586) c1000trl c1000trr (by decide +kernel) c1000trl_closed c1000trr_closed
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73341853) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 25473913427
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4ffcfff0001f0f0cfc0000c00f003cfc
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0fcc0ff00c83f203cccff
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 10113913447
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf0fc80f300c833dfcf433200f4cfc0004f000000c003303c3d
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 16513913447
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33fc0320fc80f3000403d0000c0033f3c3d
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 21633913447
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03d0c3f40f010fff00001000f403fc0cff00fc00000030000c3f00ffc
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff003cc30ff0cffc003200fc83ffd0cff4f3fd3fff40ff2
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 22913913447
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc3f333fc3f2fff403203cfcfd00f7c3d3ff00003000cfc00043fd
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 25473913447
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc0f300c83f20fcfcfd00f7c3d3ff00003000cfc0007ffd
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 1157113467
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f4032f007001300403df3f30fc33f0c00000300003f0001
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf303ccfceff3b0f30f38c0ef038ff20fcb3f2ffcb3ce
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 1160313467
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcb3fd00cb0fdc0f40fd0ff7001fff0001f3f00003000cfc3ff003d
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3c3cccf30fcffcecf38fcef338ff2ffcbc0e0f380f3
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 1163513467
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcb032c0f40320fc8001c004cfc0000c00f3f003d
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cfcf3ff380f3c3cc3cecf380ce003bc0ec338fce
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 1179513467
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0e03cc3f20038c0e000403d0000c0033f0032
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 1205113467
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300c83f2f0f80010000c0033f003d
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 1211513467
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf33ffbffef3fbc3e33f83fe00c800100f4cfc0000c003ff03f2
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 3713913487
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003d000cb0001f0004003dcc3f3f0fc0000030000c3f00001
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03f00f3f03ccf00f3cfcbf3f200fcb03f2f0fc800f3
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 21633913487
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00c83f203cc0010000c0033f003d
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 25473913487
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fc3f200f40323ff00003000cfc00040f3
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part011
