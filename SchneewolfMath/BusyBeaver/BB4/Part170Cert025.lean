import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1915M : Machine 4 := unpackMachine4 3278213217
noncomputable def c1915tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1b314000005016db3000d37d4216cc0034df5000530374b7d4216cc0002df5032130000b7d4056cc0034df5015b30000b7d400005003759306cc5000dd65014417000003000000000000c0053090000030000001d64f0c01b6cc0002df50
noncomputable def c1915tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x56c34df6cc456db0d37db316cc8402df6cc616db00b7db313216c02df6cc4000574b7db3115b6c02df6cc4014c0000dd250056c02df6cc6131400000b0d0000193c31405b31400000b0d0000037593c55b6db00b7db31
noncomputable def c1915tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 50433) c1915tll c1915tlr
noncomputable def c1915trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6cc8400dd319856db0002cc7e00015d64f3038c505000006020001400003039b3140001901614c5000dd2d9616cc0dd66151314400003757456cc0dd6615185b6c34df6cc4c85b0d37db316db3037598545b3140000d375
noncomputable def c1915trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x6db300003513cc84c0000d47715b3000dd50bdb6cc0000142f85b30000050bc014c0dd6543f005300000240db6db0034cc7e85b6c00d331f8015b0dd2cc7e85b6c000b31f8c85b0002cc7e15b6c00d331f8c5100000171b
noncomputable def c1915tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482526690987134) c1915trl c1915trr
noncomputable def c1915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482526912568113) c1915tl c1915tr
noncomputable def c1915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x37437590034dd64f0dd2c000b0000c0000), (unpackWindows 15 3 6 0x1b3213216e16db6db6c56db0056db31431440c84c85b31b6cc15b30014c000140000), c1915t⟩
theorem c1915tll_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tll.values = true := by
  decide +kernel
theorem c1915tlr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tlr.values = true := by
  decide +kernel
theorem c1915tl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 50433) c1915tll c1915tlr (by decide +kernel) c1915tll_closed c1915tlr_closed
theorem c1915trl_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trl.values = true := by
  decide +kernel
theorem c1915trr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915trr.values = true := by
  decide +kernel
theorem c1915tr_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482526690987134) c1915trl c1915trr (by decide +kernel) c1915trl_closed c1915trr_closed
theorem c1915t_closed : every (GhostNGram.checkLocal c1915M c1915S 2) c1915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482526912568113) c1915tl c1915tr (by decide +kernel) c1915tl_closed c1915tr_closed
noncomputable def c1915 : VerifiedNonhalting4 := ⟨c1915M,
  GhostNGram.check_neverHalts c1915M c1915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1915t_closed)⟩
noncomputable def c1916M : Machine 4 := unpackMachine4 3278373217
noncomputable def c1916tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36ca00002810000000ca040560fabfd02ed801cff437b60073fd0000a01f72c0bb6000bfd000000000600ac480001800001dcbc6037b6000bfd0
noncomputable def c1916tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f57fdb1017639ff6c405d817fdb12ef605ff6c77bd817fdb1a4200002e659480000b99db2800016340000fb979584200002e640560003ea5
noncomputable def c1916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106836609) c1916tll c1916tlr
noncomputable def c1916trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x37bd800b67e01763ead9f8002800060e000bdcbd838bbd800b67e650a0000c0a10b8000302def639ff6c4aca007d5e5db28000e7d690b8000302
noncomputable def c1916trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6520001a17f7b60003a4f8420001a17e908000685fded800028bcbb6007da2fdef601cd9f80560000483db28001a05c0560fb9a3f
noncomputable def c1916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806783235710) c1916trl c1916trr
noncomputable def c1916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806797966769) c1916tl c1916tr
noncomputable def c1916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xfa3ee4039f72f1f56002c0018000), (unpackWindows 12 3 5 0xdef65dec05ded94652148421086f6c2ed802b00028000), c1916t⟩
theorem c1916tll_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tll.values = true := by
  decide +kernel
theorem c1916tlr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tlr.values = true := by
  decide +kernel
theorem c1916tl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106836609) c1916tll c1916tlr (by decide +kernel) c1916tll_closed c1916tlr_closed
theorem c1916trl_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trl.values = true := by
  decide +kernel
theorem c1916trr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916trr.values = true := by
  decide +kernel
theorem c1916tr_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806783235710) c1916trl c1916trr (by decide +kernel) c1916trl_closed c1916trr_closed
theorem c1916t_closed : every (GhostNGram.checkLocal c1916M c1916S 2) c1916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806797966769) c1916tl c1916tr (by decide +kernel) c1916tl_closed c1916tr_closed
noncomputable def c1916 : VerifiedNonhalting4 := ⟨c1916M,
  GhostNGram.check_neverHalts c1916M c1916S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1916t_closed)⟩
noncomputable def c1917M : Machine 4 := unpackMachine4 3278853217
noncomputable def c1917tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x394e0000a040560f2bdc82dd801c7722f760071dc8000a01e6ac0b76000bdc800000000600ac4800018000019abc602f76000bdc8
noncomputable def c1917tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b817bbb10158000f29405b817bbb12dee05eeec6ec9000058dbb240000a0400000032810001578ca040000f35795
noncomputable def c1917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2496315523713) c1917tll c1917tlr
noncomputable def c1917trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e6af60e29ca0000e099228000382000a0001838ac900795d5016e38eeec4b7b8e3bbb1bdee38eeec6ec900038e5
noncomputable def c1917trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f760003947bdd800024bcb76007992f01583cd64fef7b807166ebdee002d9b805b8f2b66e2dee01c59b80560000483
noncomputable def c1917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066069614) c1917trl c1917trr
noncomputable def c1917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 777501617) c1917tl c1917tr
noncomputable def c1917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf23cd4038e6af1e56002c0018000), (unpackWindows 13 3 5 0x5ef72dee02deec95eec2dd802b24539ca7648a53940028000), c1917t⟩
theorem c1917tll_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tll.values = true := by
  decide +kernel
theorem c1917tlr_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tlr.values = true := by
  decide +kernel
theorem c1917tl_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2496315523713) c1917tll c1917tlr (by decide +kernel) c1917tll_closed c1917tlr_closed
theorem c1917trl_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917trl.values = true := by
  decide +kernel
theorem c1917trr_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917trr.values = true := by
  decide +kernel
theorem c1917tr_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066069614) c1917trl c1917trr (by decide +kernel) c1917trl_closed c1917trr_closed
theorem c1917t_closed : every (GhostNGram.checkLocal c1917M c1917S 2) c1917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 777501617) c1917tl c1917tr (by decide +kernel) c1917tl_closed c1917tr_closed
noncomputable def c1917 : VerifiedNonhalting4 := ⟨c1917M,
  GhostNGram.check_neverHalts c1917M c1917S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1917t_closed)⟩
noncomputable def c1918M : Machine 4 := unpackMachine4 3279013217
noncomputable def c1918tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb240000a040560f2bdc82dd801c7722f760071dc8000a01e6ac0b76000bdc800000000600ac4800018000019abc602f76000bdc8
noncomputable def c1918tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b8e3bbb12dee05eeec6f7b817bbb1000b95eeec40560003ca50001578ca06ec9000058d00003cd5e5405b817bbb1
noncomputable def c1918tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1918tll c1918tlr
noncomputable def c1918trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e6af60e29ce0000e08e738000382000a00018399228000382bdee38eeec4ac900795d5bb24000e3964538000382
noncomputable def c1918trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f760003947bdd800024bcb76007992f01583cd64fef7b807166ebdee002d9b805b8f2b66e2dee01c59b80560000483
noncomputable def c1918tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066069614) c1918trl c1918trr
noncomputable def c1918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789080947633) c1918tl c1918tr
noncomputable def c1918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf23cd4038e6af1e56002c0018000), (unpackWindows 13 3 5 0x5ef72dee02deec95eec2dd802b0e7394e7914ec9140028000), c1918t⟩
theorem c1918tll_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tll.values = true := by
  decide +kernel
theorem c1918tlr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tlr.values = true := by
  decide +kernel
theorem c1918tl_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1918tll c1918tlr (by decide +kernel) c1918tll_closed c1918tlr_closed
theorem c1918trl_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918trl.values = true := by
  decide +kernel
theorem c1918trr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918trr.values = true := by
  decide +kernel
theorem c1918tr_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066069614) c1918trl c1918trr (by decide +kernel) c1918trl_closed c1918trr_closed
theorem c1918t_closed : every (GhostNGram.checkLocal c1918M c1918S 2) c1918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789080947633) c1918tl c1918tr (by decide +kernel) c1918tl_closed c1918tr_closed
noncomputable def c1918 : VerifiedNonhalting4 := ⟨c1918M,
  GhostNGram.check_neverHalts c1918M c1918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1918t_closed)⟩
noncomputable def c1919M : Machine 4 := unpackMachine4 3279653217
noncomputable def c1919tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb960015ec8ce580057b20b960071ec82e5803bfb2339600efec8ce5801c7b20b96000bec8ce58002fb200006eef18000000000600ac48000180000a01eeec00560f6bec8
noncomputable def c1919tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5c9dfdcb12e7277f72c739c817dcb1017205f72c4b9c817dcb1000bb5f72c40000f77795cb240002a772c9000058d0000000ca040005de3281cb24001de540560003da5
noncomputable def c1919tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3489929364097) c1919tll c1919tlr
noncomputable def c1919trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb9c800b676ce72002d9d8002800060ecb24000e3b59228000382000bbbbd838b9c82bdcb1ce720af72c739c8e3dcb1017238f72c4b9c8e3dcb101720af72c4ac9007b5dd
noncomputable def c1919trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x33960003947ce58000255f396000793fce5800024bcb96007b92f01583dde4fcb9c8015676ce7200559d8b9c80716762e7203bd9db39c80ef676ce7201c59d80560000483
noncomputable def c1919tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24846448246) c1919trl c1919trr
noncomputable def c1919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546734910641) c1919tl c1919tr
noncomputable def c1919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ec7bb801500e3bbbc0778f6b0016001c0018000), (unpackWindows 9 3 5 0x67392e7202e72c9672c2e5802b00028000), c1919t⟩
theorem c1919tll_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tll.values = true := by
  decide +kernel
theorem c1919tlr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tlr.values = true := by
  decide +kernel
theorem c1919tl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3489929364097) c1919tll c1919tlr (by decide +kernel) c1919tll_closed c1919tlr_closed
theorem c1919trl_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trl.values = true := by
  decide +kernel
theorem c1919trr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919trr.values = true := by
  decide +kernel
theorem c1919tr_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24846448246) c1919trl c1919trr (by decide +kernel) c1919trl_closed c1919trr_closed
theorem c1919t_closed : every (GhostNGram.checkLocal c1919M c1919S 2) c1919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546734910641) c1919tl c1919tr (by decide +kernel) c1919tl_closed c1919tr_closed
noncomputable def c1919 : VerifiedNonhalting4 := ⟨c1919M,
  GhostNGram.check_neverHalts c1919M c1919S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1919t_closed)⟩
noncomputable def c1920M : Machine 4 := unpackMachine4 3279813217
noncomputable def c1920tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36ca0000281a42c0000a040560fabfd02ed801cff437b60073fd0000a01f72c0bb6000bfd000000000600ac480001800001dcbc6037b6000bfd0
noncomputable def c1920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17639ff6c4bbd817fdb1def605ff6c4002f57fdb100003ee5e540560003ea50000000ca0400065e3281db28000163405d817fdb1
noncomputable def c1920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3095329243777) c1920tll c1920tlr
noncomputable def c1920trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d0b00078162ef6002d9f8002f72f60edb28001e05a90b0007816650a0000e0a1628000382def639ff6c4aca007d5e5db28000e7d4002800060e
noncomputable def c1920trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xded8000e93f7b60000a2f2ed801f68bc0560fb9a3f0158000120d9480000b1f01763ead9f8bbd807367edef601cd9fa1680000b1f
noncomputable def c1920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830439786110) c1920trl c1920trr
noncomputable def c1920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806797966769) c1920tl c1920tr
noncomputable def c1920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xfa3ee4039f72f1f56002c0018000), (unpackWindows 13 3 5 0x6f7b2ef602eed0b5216db290b419486f6c2ed802b00028000), c1920t⟩
theorem c1920tll_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tll.values = true := by
  decide +kernel
theorem c1920tlr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tlr.values = true := by
  decide +kernel
theorem c1920tl_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3095329243777) c1920tll c1920tlr (by decide +kernel) c1920tll_closed c1920tlr_closed
theorem c1920trl_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920trl.values = true := by
  decide +kernel
theorem c1920trr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920trr.values = true := by
  decide +kernel
theorem c1920tr_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830439786110) c1920trl c1920trr (by decide +kernel) c1920trl_closed c1920trr_closed
theorem c1920t_closed : every (GhostNGram.checkLocal c1920M c1920S 2) c1920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806797966769) c1920tl c1920tr (by decide +kernel) c1920tl_closed c1920tr_closed
noncomputable def c1920 : VerifiedNonhalting4 := ⟨c1920M,
  GhostNGram.check_neverHalts c1920M c1920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1920t_closed)⟩
noncomputable def c1921M : Machine 4 := unpackMachine4 3279973217
noncomputable def c1921tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6db3000d37d41b314000005016db30000b7d40014c0dd2df5015b3000d37d41b3140005df4084c5000177d0000007593c3000000000000c005309000003000001400dd64c056cc0002df50
noncomputable def c1921tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x574b7db310056c34df6cc4015b00b7db3115b6c02df6cc5b6db00b7db310000037593c54c5100000171d0000000031404000064f0c5016cc5000002c34014c0000dd25
noncomputable def c1921tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 583926573696257) c1921tll c1921tlr
noncomputable def c1921trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6db6c000b31f8015b0dd2cc7e000140000303800057593cc0e15b6c000b31f8531400374b656cc5000034dd5b6cc0177e1516db6c34df6cc456cc0177e1513213005df8544c50500000702
noncomputable def c1921trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1b6cc0000d44f321300000517db6cc0000142f15b3000dd50bc014c0dd6543f005300000240db3140001d0176db6c00d331f9b3210005cc7e84c84001731fa13140001d017
noncomputable def c1921tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95498601286782) c1921trl c1921trr
noncomputable def c1921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 95498819590961) c1921tl c1921tr
noncomputable def c1921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0xdd0dd6400170034dd64f0dd2c000b0000c0000), (unpackWindows 13 3 6 0x213216cc85b6db15b6c015b84c51b31432131b6cc15b30014c000140000), c1921t⟩
theorem c1921tll_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tll.values = true := by
  decide +kernel
theorem c1921tlr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tlr.values = true := by
  decide +kernel
theorem c1921tl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 583926573696257) c1921tll c1921tlr (by decide +kernel) c1921tll_closed c1921tlr_closed
theorem c1921trl_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trl.values = true := by
  decide +kernel
theorem c1921trr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921trr.values = true := by
  decide +kernel
theorem c1921tr_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95498601286782) c1921trl c1921trr (by decide +kernel) c1921trl_closed c1921trr_closed
theorem c1921t_closed : every (GhostNGram.checkLocal c1921M c1921S 2) c1921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 95498819590961) c1921tl c1921tr (by decide +kernel) c1921tl_closed c1921tr_closed
noncomputable def c1921 : VerifiedNonhalting4 := ⟨c1921M,
  GhostNGram.check_neverHalts c1921M c1921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1921t_closed)⟩
noncomputable def c1922M : Machine 4 := unpackMachine4 4556933217
noncomputable def c1922tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4310000e2740540e2f9b1000038bd65400000032810000f58ca04054000389d621801c5e8000280717a02a1801c5e81883800018000000000600a838000180000117ac60268600717a0
noncomputable def c1922tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4310000d91d134000364743100000e0e689807143e01500000e0c0540e2f62f2a2601c50f8002c5eb40e2a1801c50f9886000040e44d038be6c4002800040e9a180001039889807143e
noncomputable def c1922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152139852209) c1922tl c1922tr
noncomputable def c1922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x711c5f17ac0018000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c1922t⟩
theorem c1922tl_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tl.values = true := by
  decide +kernel
theorem c1922tr_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922tr.values = true := by
  decide +kernel
theorem c1922t_closed : every (GhostNGram.checkLocal c1922M c1922S 2) c1922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152139852209) c1922tl c1922tr (by decide +kernel) c1922tl_closed c1922tr_closed
noncomputable def c1922 : VerifiedNonhalting4 := ⟨c1922M,
  GhostNGram.check_neverHalts c1922M c1922S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1922t_closed)⟩
noncomputable def c1923M : Machine 4 := unpackMachine4 5836933217
noncomputable def c1923tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x729c01ceaa0a870073aa8ba1c01ceaa00004e2d18000000000600a838000180728e000060000280738a0
noncomputable def c1923tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55d039d6ee40540e75bb945d039d6ee50e5000399d0001168ca040000e716950150000e6754e5000399d
noncomputable def c1923tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1923tll c1923tlr
noncomputable def c1923tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4394000dd3d174000374f55d0000dd3c0540e71737ba1c000143dca7000050f2a1c01cd51d0e5000038372ae01cd15805400003832a2e01cd1594e50e75bb9000a0001038002ce2d40eba2e01cd1594e50000383
noncomputable def c1923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1160998509497) c1923tl c1923tr
noncomputable def c1923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731ce338b40018000), (unpackWindows 13 3 5 0x3957ba2e545dca75d0e2a1ca7290e52ae845d002a00028000), c1923t⟩
theorem c1923tll_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tll.values = true := by
  decide +kernel
theorem c1923tlr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tlr.values = true := by
  decide +kernel
theorem c1923tl_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1923tll c1923tlr (by decide +kernel) c1923tll_closed c1923tlr_closed
theorem c1923tr_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923tr.values = true := by
  decide +kernel
theorem c1923t_closed : every (GhostNGram.checkLocal c1923M c1923S 2) c1923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1160998509497) c1923tl c1923tr (by decide +kernel) c1923tl_closed c1923tr_closed
noncomputable def c1923 : VerifiedNonhalting4 := ⟨c1923M,
  GhostNGram.check_neverHalts c1923M c1923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1923t_closed)⟩
noncomputable def c1924M : Machine 4 := unpackMachine4 8396933217
noncomputable def c1924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f40ff0003c40ff10fcc003f0000c330300ccc033f0
noncomputable def c1924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3c3fce03ff4300e0cf38c033
noncomputable def c1924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1924tl c1924tr
noncomputable def c1924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1924t⟩
theorem c1924tl_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tl.values = true := by
  decide +kernel
theorem c1924tr_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924tr.values = true := by
  decide +kernel
theorem c1924t_closed : every (GhostNGram.checkLocal c1924M c1924S 2) c1924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1924tl c1924tr (by decide +kernel) c1924tl_closed c1924tr_closed
noncomputable def c1924 : VerifiedNonhalting4 := ⟨c1924M,
  GhostNGram.check_neverHalts c1924M c1924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1924t_closed)⟩
noncomputable def c1925M : Machine 4 := unpackMachine4 9677413217
noncomputable def c1925tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812cec01d6281f3b00758a0b4ec01d6280000562b18000000000600a838000180b20e000060000280758a0
noncomputable def c1925tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d3b006c9a1b4de01b2684b3b006c9a17cec01b2684b37806c9a100003ac56540540003a9d9d90000ea75f37806c9a1
noncomputable def c1925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72757889) c1925tll c1925tlr
noncomputable def c1925trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27698003b32b4ec0001038002d62b40e9be6000ecc8002800040e01663ac5f666f98eb17d99da63ac5f65f3b000040e
noncomputable def c1925trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x276400036579d900000e0c0540eb162f9bd0000d95cb3b00754462cde01d5119f378075446b4de01d51180540000383
noncomputable def c1925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24040381234) c1925trl c1925trr
noncomputable def c1925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761448865) c1925tl c1925tr
noncomputable def c1925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x751d6358ac0018000), (unpackWindows 13 3 5 0x5a767cec59da769cdf3016769bdf37966f9d9002a00028000), c1925t⟩
theorem c1925tll_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tll.values = true := by
  decide +kernel
theorem c1925tlr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tlr.values = true := by
  decide +kernel
theorem c1925tl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72757889) c1925tll c1925tlr (by decide +kernel) c1925tll_closed c1925tlr_closed
theorem c1925trl_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trl.values = true := by
  decide +kernel
theorem c1925trr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925trr.values = true := by
  decide +kernel
theorem c1925tr_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24040381234) c1925trl c1925trr (by decide +kernel) c1925trl_closed c1925trr_closed
theorem c1925t_closed : every (GhostNGram.checkLocal c1925M c1925S 2) c1925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761448865) c1925tl c1925tr (by decide +kernel) c1925tl_closed c1925tr_closed
noncomputable def c1925 : VerifiedNonhalting4 := ⟨c1925M,
  GhostNGram.check_neverHalts c1925M c1925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1925t_closed)⟩
noncomputable def c1926M : Machine 4 := unpackMachine4 9678373217
noncomputable def c1926tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0303103fc033f0ccfc03ff0cc3c33f30003c33c30000c33030cccc33cf0
noncomputable def c1926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffd3c008c3fd303f4ccfd03ff40ff1000f400f10ccc43f3100fc40c3d
noncomputable def c1926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c1926tll c1926tlr
noncomputable def c1926trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300cccc330cf3830ce0f3383fce0c038f3c23ff08f0c23cc08ff023f3083c0e
noncomputable def c1926trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf33c3c3f0f3333c3c0f30c3c300f33cccc00f3303c330f
noncomputable def c1926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49971) c1926trl c1926trr
noncomputable def c1926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c1926tl c1926tr
noncomputable def c1926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1926t⟩
theorem c1926tll_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tll.values = true := by
  decide +kernel
theorem c1926tlr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tlr.values = true := by
  decide +kernel
theorem c1926tl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c1926tll c1926tlr (by decide +kernel) c1926tll_closed c1926tlr_closed
theorem c1926trl_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trl.values = true := by
  decide +kernel
theorem c1926trr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926trr.values = true := by
  decide +kernel
theorem c1926tr_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49971) c1926trl c1926trr (by decide +kernel) c1926trl_closed c1926trr_closed
theorem c1926t_closed : every (GhostNGram.checkLocal c1926M c1926S 2) c1926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c1926tl c1926tr (by decide +kernel) c1926tl_closed c1926tr_closed
noncomputable def c1926 : VerifiedNonhalting4 := ⟨c1926M,
  GhostNGram.check_neverHalts c1926M c1926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1926t_closed)⟩
noncomputable def c1927M : Machine 4 := unpackMachine4 9679813217
noncomputable def c1927tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff400f103fc4c0fd03fc03331000c330300cfc03f31
noncomputable def c1927tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf300ccc0cf30f3c33ce3cfc8fff20c0383fce
noncomputable def c1927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1927tl c1927tr
noncomputable def c1927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1927t⟩
theorem c1927tl_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tl.values = true := by
  decide +kernel
theorem c1927tr_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927tr.values = true := by
  decide +kernel
theorem c1927t_closed : every (GhostNGram.checkLocal c1927M c1927S 2) c1927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1927tl c1927tr (by decide +kernel) c1927tl_closed c1927tr_closed
noncomputable def c1927 : VerifiedNonhalting4 := ⟨c1927M,
  GhostNGram.check_neverHalts c1927M c1927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1927t_closed)⟩
noncomputable def c1928M : Machine 4 := unpackMachine4 9679973217
noncomputable def c1928tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43c310ccc43f310cfc00ff0000c33030033c03031
noncomputable def c1928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f23c0c8f3323fcc8c0fd03fc4033d03cf40ffd
noncomputable def c1928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1928tll c1928tlr
noncomputable def c1928trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00f0cf383fce300cc30ce3cfc8fff20c0383cce
noncomputable def c1928trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf30f3c33cf33f3ccccf33c3cc0cf0c33c3ccf
noncomputable def c1928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c1928trl c1928trr
noncomputable def c1928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1928tl c1928tr
noncomputable def c1928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1928t⟩
theorem c1928tll_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tll.values = true := by
  decide +kernel
theorem c1928tlr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tlr.values = true := by
  decide +kernel
theorem c1928tl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1928tll c1928tlr (by decide +kernel) c1928tll_closed c1928tlr_closed
theorem c1928trl_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trl.values = true := by
  decide +kernel
theorem c1928trr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928trr.values = true := by
  decide +kernel
theorem c1928tr_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c1928trl c1928trr (by decide +kernel) c1928trl_closed c1928trr_closed
theorem c1928t_closed : every (GhostNGram.checkLocal c1928M c1928S 2) c1928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1928tl c1928tr (by decide +kernel) c1928tl_closed c1928tr_closed
noncomputable def c1928 : VerifiedNonhalting4 := ⟨c1928M,
  GhostNGram.check_neverHalts c1928M c1928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1928t_closed)⟩
noncomputable def c1929M : Machine 4 := unpackMachine4 10957253217
noncomputable def c1929tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c43ff0cffc333f0000c330300cfc00ff0
noncomputable def c1929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0080ffd33ff4cff1303c4c3f103fc4c0fd
noncomputable def c1929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1929tll c1929tlr
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc0cf30f3cc0330ff3b3fce3003c33cecc03b30cecfc083302ccc083f020c03b33ce
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1929t⟩
theorem c1929tll_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tll.values = true := by
  decide +kernel
theorem c1929tlr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tlr.values = true := by
  decide +kernel
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1929tll c1929tlr (by decide +kernel) c1929tll_closed c1929tlr_closed
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 10957413217
noncomputable def c1930tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32812cac01d6281f2b00758a0b4ac01d6280000562b18000000000600a838000180b20e000060000280758a0
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d2b000040e95a43ac5f64002800040e7cac00010380590eb17d900003ac56540540003a9d9590000ea764f90eb17d9
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72757889) c1930tll c1930tlr
noncomputable def c1930trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x25690003b32b4ac01b2488002d62c92293e4000ecc8b2b006c9222c9e01b2489f27806c922b49e01b2489f2b006c922
noncomputable def c1930trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2564000365795900000e0c0540eb162f93d0000d95cb2b00754462c9e01d5119f278075446b49e01d51180540000383
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23906163506) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761443342) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x751d6358ac0018000), (unpackWindows 13 3 5 0x5a567cac595a56949f20165693df27964f959002a00028000), c1930t⟩
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tll.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tlr.values = true := by
  decide +kernel
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72757889) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trl.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trr.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23906163506) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761443342) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 10958053217
noncomputable def c1931tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f003fc330f0cf3c033f0cccc33f30000c33030cf0c000f0
noncomputable def c1931tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4c0fd333f4c3fd03fc4003dcffc000f100fc40c3d
noncomputable def c1931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1931tll c1931tlr
noncomputable def c1931trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce300cc30ce0f33833ce0fc08300e0c0083c020cc083c0e
noncomputable def c1931trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf3303cc30f30ccccf333003ccf0f
noncomputable def c1931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c1931trl c1931trr
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1931t⟩
theorem c1931tll_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tll.values = true := by
  decide +kernel
theorem c1931tlr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tlr.values = true := by
  decide +kernel
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1931tll c1931tlr (by decide +kernel) c1931tll_closed c1931tlr_closed
theorem c1931trl_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trl.values = true := by
  decide +kernel
theorem c1931trr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931trr.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c1931trl c1931trr (by decide +kernel) c1931trl_closed c1931trr_closed
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 2) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 10958213217
noncomputable def c1932tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd03ff400f103fc4c0fd0cfc00ff0000c330300c3c03ff0
noncomputable def c1932tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cf33f3c033303cccc0cf0cf383fce0fc08300e03038c033
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c1932t⟩
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  decide +kernel
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 10958373217
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33f30cc3c33cf00f0c33c30000c03030cc0c33330
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd03fc400fd303f73ff0ccfc00ff00ffc000f1
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce0c0383c0e0cf38330203ff4cffd000083f02
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3ccf33300cccc3330ccc0c0f
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 10959653217
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f40cfd0cfc00ff0000c3303000fc000f1
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3c3fce0fcc8300e0cf38c033
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 10959813217
noncomputable def c1935tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc33cf00cfc333f0cccc33f30000c33030cf0c330f0
noncomputable def c1935tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3230ff40ffd33ff4c0fdcffc000f103fc4ccfd
noncomputable def c1935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c1935tll c1935tlr
noncomputable def c1935trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fce0f0380cce0cf380ff20fcc800f200fc8300e
noncomputable def c1935trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf3033ccccf30f3c030f330ccc33333ccc0f0f
noncomputable def c1935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c1935trl c1935trr
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1935t⟩
theorem c1935tll_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tll.values = true := by
  decide +kernel
theorem c1935tlr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlr.values = true := by
  decide +kernel
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c1935tll c1935tlr (by decide +kernel) c1935tll_closed c1935tlr_closed
theorem c1935trl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trl.values = true := by
  decide +kernel
theorem c1935trr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trr.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c1935trl c1935trr (by decide +kernel) c1935trl_closed c1935trr_closed
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 12236933257
noncomputable def c1936tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccfc0ff0ffc3cf000c0c30f0c03f0
noncomputable def c1936tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f13f33fcc03c43f1
noncomputable def c1936tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1936tll c1936tlr
noncomputable def c1936trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccefff4c0e333b3fd33f7cfd0ff4ffd
noncomputable def c1936trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffccf00fc33fc33ff3b03330ccf33
noncomputable def c1936tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1936trl c1936trr
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1936t⟩
theorem c1936tll_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tll.values = true := by
  decide +kernel
theorem c1936tlr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tlr.values = true := by
  decide +kernel
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1936tll c1936tlr (by decide +kernel) c1936tll_closed c1936tlr_closed
theorem c1936trl_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936trl.values = true := by
  decide +kernel
theorem c1936trr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936trr.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1936trl c1936trr (by decide +kernel) c1936trl_closed c1936trr_closed
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 1) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 12236933277
noncomputable def c1937tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf30fcc3fc3ff00f33cf00fc3c3000c0c3033c33f0
noncomputable def c1937tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc3f4cfdf3f4ff1ffc43f103c70f1cfc40fd
noncomputable def c1937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1937tll c1937tlr
noncomputable def c1937trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033cf38fceff38ccef3380cefff4c0ec3383ce
noncomputable def c1937trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00f033f0cf3ccff33f0cc333cccc00f
noncomputable def c1937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1937trl c1937trr
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1937t⟩
theorem c1937tll_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tll.values = true := by
  decide +kernel
theorem c1937tlr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tlr.values = true := by
  decide +kernel
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1937tll c1937tlr (by decide +kernel) c1937tll_closed c1937tlr_closed
theorem c1937trl_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937trl.values = true := by
  decide +kernel
theorem c1937trr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937trr.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1937trl c1937trr (by decide +kernel) c1937trl_closed c1937trr_closed
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 1) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 12236933457
noncomputable def c1938tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc0ff0ffc3cf000c0c30f0c03f0
noncomputable def c1938tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f13ff3ffc03c43f1
noncomputable def c1938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1938tll c1938tlr
noncomputable def c1938trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccefff4c0e333b3fd33f7cfd0ff4ffd
noncomputable def c1938trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffccf00fc33fc33ff3b03330ccf33
noncomputable def c1938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1938trl c1938trr
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1938t⟩
theorem c1938tll_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tll.values = true := by
  decide +kernel
theorem c1938tlr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tlr.values = true := by
  decide +kernel
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1938tll c1938tlr (by decide +kernel) c1938tll_closed c1938tlr_closed
theorem c1938trl_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938trl.values = true := by
  decide +kernel
theorem c1938trr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938trr.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1938trl c1938trr (by decide +kernel) c1938trl_closed c1938trr_closed
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 1) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 12236933477
noncomputable def c1939tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccfc0ff0ffc3cf000c0c30f0c03f0
noncomputable def c1939tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f13ff3ffc03c43f1
noncomputable def c1939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1939tll c1939tlr
noncomputable def c1939trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccefff4c0e333b3fd33f7cfd0ff4ffd
noncomputable def c1939trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cffccf00fc33fc33ff3b03330ccf33
noncomputable def c1939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1939trl c1939trr
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1939t⟩
theorem c1939tll_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tll.values = true := by
  decide +kernel
theorem c1939tlr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tlr.values = true := by
  decide +kernel
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1939tll c1939tlr (by decide +kernel) c1939tll_closed c1939tlr_closed
theorem c1939trl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939trl.values = true := by
  decide +kernel
theorem c1939trr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939trr.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1939trl c1939trr (by decide +kernel) c1939trl_closed c1939trr_closed
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 14796933257
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55e328100003bd5e54aa9c5b9454000b16e6aa0aa980774540000000ca04aa980716a02aa716c5a800005eaf18000000000600aa3800018000019abc6000028077aa8
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1543bd66fc05537359bf000b7abd438002e6af50e01540000e0d5340e2d8e554d0d8b6394055362dccd0154000ee740550e2dccd54d0000e374002800050e
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57890709) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8b7201ddb9a8ef58b6201c7357deaf6c5a38b40018000), (unpackWindows 4 3 5 0x2aa602a80028000), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 2) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57890709) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 14796933357
noncomputable def c1941tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccfc330f00f3c33cf0cccc33f30000c33030cf0c030f0
noncomputable def c1941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcc003c730cccf33333cccf033330c0ffc33ff0cc0333f0c
noncomputable def c1941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4080) c1941tll c1941tlr
noncomputable def c1941trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffd0c03803fd30ff40ffd33cf4c0fd300f4cc3d30cf4ccfd
noncomputable def c1941trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc0ff333fcc3ff330ccc3330cf383fce300cccf33
noncomputable def c1941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1941trl c1941trr
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1941t⟩
theorem c1941tll_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tll.values = true := by
  decide +kernel
theorem c1941tlr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tlr.values = true := by
  decide +kernel
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4080) c1941tll c1941tlr (by decide +kernel) c1941tll_closed c1941tlr_closed
theorem c1941trl_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trl.values = true := by
  decide +kernel
theorem c1941trr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941trr.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1941trl c1941trr (by decide +kernel) c1941trl_closed c1941trr_closed
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 2) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 14796933377
noncomputable def c1942tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x550079af02dd401e6bc15c68003864000a01e6aa0aa98079454573401e6ba000066af180e69a00010335a6800018000000000600aa38000180571a0000602ea9800040c
noncomputable def c1942tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x572e3cd6ea79ad0003cb52dee3cd6ea6f7b8f35ba9e5ee3cd6ea40550003c9d000a3cd6ea400055e3281e5d401e6bc0000000328100003cd5e5405b8f35ba9
noncomputable def c1942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261222853360) c1942tll c1942tlr
noncomputable def c1942trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x550f28e4e016e01e555af750008e4ebab801c34d8b750008e4ee5d40023938002e6af50e573400234daeae0f35be9bab8000f2d4aae0f35be9000a0001438aae0070d36
noncomputable def c1942trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdd4000e79f97500039e701543cd66fd5cd00036c32dd4000e79f9ad00006a3bab80001a8d5cb8079556bdee01e555b97b807955601540000e0caae00796a3
noncomputable def c1942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066519894) c1942trl c1942trr
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733902552245) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e6b9abc0018000), (unpackWindows 15 3 5 0x17570aae2b9ae6b4ae5f97bdef72dee02df9755eea2dd402a80028000), c1942t⟩
theorem c1942tll_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tll.values = true := by
  decide +kernel
theorem c1942tlr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tlr.values = true := by
  decide +kernel
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261222853360) c1942tll c1942tlr (by decide +kernel) c1942tll_closed c1942tlr_closed
theorem c1942trl_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trl.values = true := by
  decide +kernel
theorem c1942trr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942trr.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066519894) c1942trl c1942trr (by decide +kernel) c1942trl_closed c1942trr_closed
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 2) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733902552245) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 14796933457
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04aa980716b42aa601dd350aa980716a400000000600aa3800018000017abc6000028077aa8
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1543bd66fc002deaf50e01540000e0d53480038dd00003bd5e540550003b9d54da000e314002800050e
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771deb7abc0018000), (unpackWindows 4 3 5 0x2aa602a80028000), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 2) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 14796933477
noncomputable def c1944tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5769bcbfad0002807bca8a36601ef2a1346800018000000000600aa380001809a8e00006000006f31180
noncomputable def c1944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3de625400000032810001988ca07b4680039ec55d201ff3400557f2fedc2aae01ed393b4680039fc
noncomputable def c1944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2876134063796) c1944tll c1944tlr
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x576801fdb9c0550f79bc7a76801edb9db35000038355d2000e9b80550000383ba680001a3fb4e8f79a3ea3660001438002ef3150eed1a3de5f35b350003d9d2aae3fe5e96e9a0003fb5000a0001438aae8ff9a3e
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817029533) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1fc03d8ff91ef3bcc40018000), (unpackWindows 13 3 5 0x769d2aba555e9da2bb4ba6946cfb46b66a0154aba40028000), c1944t⟩
theorem c1944tll_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tll.values = true := by
  decide +kernel
theorem c1944tlr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tlr.values = true := by
  decide +kernel
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2876134063796) c1944tll c1944tlr (by decide +kernel) c1944tll_closed c1944tlr_closed
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 2) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817029533) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
