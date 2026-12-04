import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1849M : Machine 4 := unpackMachine4 7717355477
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff37ccd3f340c1f3f3ffc3337c3c00f0c3cf3c0030f0c3f30ffc3f3c
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ff3fbc3efcfbffe3fc8cf2f3c8f32f0c8332fccbff2
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 7717355537
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff3cfc0ff00fcf0f3f3c33f003c0fc3ff003c0030f0c3f30f3c0c3c
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3fcfef0fbf3efff8cf2ff34332f3340c10f04ccd3f34ff2
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 7717355557
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x304f0cdfcfc3fff0030f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cfc3e3ccf8ff3e0c3c83cf23cf34ffcd00cc8f03e
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 7717355577
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f34ccdf337ffcfcf3cfc0307c3c00f0c3cf3c0030f0c3f30ffc0f3c
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3cffe33fbcfefffbf3ef0f8f3e3fc833203c8cf230f80fe
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 9061355217
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d3c337fff0ff3c3f3f000307f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccf8ff3e0000c3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 2) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 9125355217
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x196d25496d6ee349525b40040ed47498ee2000ecb40045254749000149525940000ed491d01da000ecb7715800018000000000600ed580001800000000c805bb88003b2d
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x334951ae800c8ed46ba000e000da480004a8eca200016a3b288076800058e6ee2000163a3b88ed496d065a3b525b5bb88ed496d00000190e0a3b8800058e
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454794357101) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ee201db74a3b88076dd26ee36a4b74a3b8da92dd2065a01db749bb8ca92dd28ee32a4b74b71d8ed48cadc77495232b2dd8ed48ca065b2a4b748196da92dd2
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb7601da91f71d8076a47dc772a4a91f2ddda92a47dc776a4a91c00cda92a37000e01da8dc0005a92403dc76000e3680004a9240300332a4a8df2ddca92a47
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495432304858) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3495518619850) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d876a5254b5252a480018000), (unpackWindows 9 3 5 0x6e3bcb7600663b8b771065a03b40038000), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454794357101) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495432304858) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3495518619850) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 9189355217
noncomputable def c1855tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x768e928656e5f284a195f97ca1286501db284a195b978003a2d7e5e000e8b4087ca128650001284ac840004a1281d00003a4a0772f5800018000000000600ed580001800000000c8040768003a2d
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b723a49f090fc8e927c2cbf32849f08edcca127c243f32849f080040e927c2000e000da48076800058e7e5e000163800000643826e5e3a4a195f978e9286500010958e080044a127c2
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36388284517) c1855tll c1855tlr
noncomputable def c1855trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4250403cbf2000df48003ca126da7e5e01d33280878074cca6e5e01d33290fc80037d26e5f4943328076d250cca021f4943329b97c250cca01db0943328087c250cca7e5f0943329f97d250cca
noncomputable def c1855trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x43f201d24ff2fc807493fcbf349424fcedcd25093f43f349424fcedc807493fcbf309424fcedcc25093f43f309424fc0038074937000f09424dc003d250937001109424fc004525093f
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86311939) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503769069506) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d07494a12a4a109400018000), (unpackWindows 10 3 5 0x32fca1f93b72fcbdb97810f01da00200038000), c1855t⟩
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tll.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlr.values = true := by
  decide +kernel
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36388284517) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trl.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trr.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86311939) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503769069506) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 9253355217
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x36fe800038200000190e08e738000382e9ce0000e09fd3800038200003b524740778003b2d00000000600ef580001800000000c80510f000cc41
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x443c000e16c0038076a3f00103b5212c0880076f53022006637e80005a92403000e000de4a1b78000eb244360031f8a1e8000060f
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078038414) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x761da800300018000), (unpackWindows 12 3 5 0x443db7f510d811086de03bc0043fa7e9ce739c0038000), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 2) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078038414) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 9381355217
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034f0cdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccf8ff3e0000c3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 9445355217
noncomputable def c1858tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6ddf284a195f97ca1286501da000e8b5f978003a2d01db284a1740004a082010001284a0772f5800018000000000600ed580001800000000c8040000e9281d
noncomputable def c1858tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xedbca127c2bbf32849f08003ca0869201db0942e88076d250ba201da0001639f97800058e7e5e3a4a194000006438200010410e080038003692
noncomputable def c1858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1887519189093) c1858tll c1858tlr
noncomputable def c1858trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efc80037d2cbf2000df49f97d250cca6dde01d3329f978074cca6ddf0943329f97c250cca3b6e3a49f0aefc8e927c2cbf23a49f09b77d250cca
noncomputable def c1858trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2efc807493fcbf201d24fcedbd25093fbbf349424ff2fcd25093f3b6f09424feefcc25093f0001494100c003c250937000e01d24df2fcc25093f
noncomputable def c1858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69534723) c1858trl c1858trr
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503831459778) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe83a4a509525084a128200018000), (unpackWindows 8 3 5 0xcbf377e4edbbf2f6dde03b40038000), c1858t⟩
theorem c1858tll_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tll.values = true := by
  decide +kernel
theorem c1858tlr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tlr.values = true := by
  decide +kernel
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1887519189093) c1858tll c1858tlr (by decide +kernel) c1858tll_closed c1858tlr_closed
theorem c1858trl_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trl.values = true := by
  decide +kernel
theorem c1858trr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858trr.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69534723) c1858trl c1858trr (by decide +kernel) c1858trl_closed c1858trr_closed
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 2) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503831459778) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 9509355217
noncomputable def c1859tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1da3a4a195b97ca128657e5f284a194076ca128657e5e000e8b4003ca1285d3ddf284a1940768003a2d0001284a0740000e9281d0000000c80400000001803b5600006032f5800018000012848805b978003a2d
noncomputable def c1859tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1ee3a49f0aefcca127c2cbf32849f0807bca127c2000f0942e88003d250ba23b732849f08003800369201da0001639f97800058e00010910e09b978e928657e5e3a4a194000006438200012820e08003ca12692
noncomputable def c1859tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062885468261) c1859tll c1859tlr
noncomputable def c1859trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1094100eefc80037d2cbf2000df49b978074cca7e5f4943328f778074cca7e5e01d3328f77d250cca7e5f0943328076d250cca3ddf094332aefc8e927c2cbf23a49f08076c250cca6e5f0943329b97d250cca
noncomputable def c1859trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32fc807493f3b7201d24feefc807493fbbf349424fc07bd25093f3b7349424ff2fcd25093fbbf309424fc07bc25093f3b7309424fc003d2509370001094247c003c250937000e01d24df2fcc25093f
noncomputable def c1859tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86311939) c1859trl c1859trr
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021277972418) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d07494a12a4a109400018000), (unpackWindows 10 3 5 0x32fcddf93b7203ddf97b72f3dde03b40038000), c1859t⟩
theorem c1859tll_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tll.values = true := by
  decide +kernel
theorem c1859tlr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tlr.values = true := by
  decide +kernel
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062885468261) c1859tll c1859tlr (by decide +kernel) c1859tll_closed c1859tlr_closed
theorem c1859trl_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trl.values = true := by
  decide +kernel
theorem c1859trr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859trr.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86311939) c1859trl c1859trr (by decide +kernel) c1859trl_closed c1859trr_closed
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 2) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021277972418) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 9573355217
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034f0cdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccf8ff3e0000c3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 2) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 9701355217
noncomputable def c1861tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f0fccc3ff300c3c03c30000c03030fc0c3fc30
noncomputable def c1861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33400c1030343ff0ff3c033f0fcfc3fff0
noncomputable def c1861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15600) c1861tll c1861tlr
noncomputable def c1861trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c803320c3c80fcd3f33403cd3cf34ffcd
noncomputable def c1861trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c0f330cc3c00333f0f8f33e3fcf80333
noncomputable def c1861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1861trl c1861trr
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1861t⟩
theorem c1861tll_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tll.values = true := by
  decide +kernel
theorem c1861tlr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tlr.values = true := by
  decide +kernel
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15600) c1861tll c1861tlr (by decide +kernel) c1861tll_closed c1861tlr_closed
theorem c1861trl_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trl.values = true := by
  decide +kernel
theorem c1861trr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861trr.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1861trl c1861trr (by decide +kernel) c1861trl_closed c1861trr_closed
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 2) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 9765355217
noncomputable def c1862tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf0ff3c3ff300c3c3f0f00f0c3fc30000c03030fc0c3f330
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0430c10f30433c10c0043c01fcfc03ff0fffc000c1
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1862tll c1862tlr
noncomputable def c1862trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf2000f8ffcd00cc830f200f34f3cd00334f0cd3f3340fcd
noncomputable def c1862trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c033303ccc330f03cf8ff3e3f0f8033e3ccf80033
noncomputable def c1862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1862trl c1862trr
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1862t⟩
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tll.values = true := by
  decide +kernel
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tlr.values = true := by
  decide +kernel
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862trl_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trl.values = true := by
  decide +kernel
theorem c1862trr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862trr.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1862trl c1862trr (by decide +kernel) c1862trl_closed c1862trr_closed
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 2) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 9829355217
noncomputable def c1863tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7e5f284a1940768003a2d7e5e000e8b4097ca128650000000c8040000e9281d00000000600ed58000180cbd600006000004a12b25
noncomputable def c1863tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12fc8e927c24bf32849f0b2fcca127c200123a49f09f97800058e7e5e3a4a194000006438201da00016380038003692
noncomputable def c1863tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40683251813) c1863tll c1863tlr
noncomputable def c1863trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1494120d2fc80037d2cbf2000df48004ca127da7e5f49433280978074cca025f0943329f97c250cca025f4943329f978074cca
noncomputable def c1863trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32fc807493f4bf349424ff2fcd25093f4bf201d24ff2fcc25093f000e01d24dc004c25093f4bf309424fc004d25093f
noncomputable def c1863tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69559427) c1863trl c1863trr
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3503769069506) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1d07494a12a4a109400018000), (unpackWindows 8 3 5 0xcbf297e5f97812f01da00240038000), c1863t⟩
theorem c1863tll_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tll.values = true := by
  decide +kernel
theorem c1863tlr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tlr.values = true := by
  decide +kernel
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40683251813) c1863tll c1863tlr (by decide +kernel) c1863tll_closed c1863tlr_closed
theorem c1863trl_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trl.values = true := by
  decide +kernel
theorem c1863trr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863trr.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69559427) c1863trl c1863trr (by decide +kernel) c1863trl_closed c1863trr_closed
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 2) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3503769069506) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 9893355217
noncomputable def c1864tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7c71c00001c0894e100031a4d00024c69c693471c70000070200001c69c100400000d85941d0000000000c0073cb00000300000000003100401cf0000d82d
noncomputable def c1864tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x117d100001f320001cc69c3c48000771a70f123df4400007cc801cf00000b0e7d17c00001c0800000031070200001a7041c0800070000cf12
noncomputable def c1864tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 307618442643202) c1864tll c1864tlr
noncomputable def c1864trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1cf69c69f720073c031a7dc8f7d100c69f7245f44031a7dc873df71a7116a7d17c000c45a873df31a7116a7d17cc69c45a9f45f71a7116a
noncomputable def c1864trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x25300c69c870002436164d4c02530036215b2538400034d8c000069c69c2745f45a71a7dc80000616509034e14c0000303c00070036163f
noncomputable def c1864tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272478794850162) c1864trl c1864trr
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127401615102314) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1c69c31a71a71a00c6800d80d858000c0000c0000), (unpackWindows 13 3 6 0x94e17d17c73df0094d17d13df4401cf0002517c77c71c71c70001c0000), c1864t⟩
theorem c1864tll_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tll.values = true := by
  decide +kernel
theorem c1864tlr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tlr.values = true := by
  decide +kernel
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 307618442643202) c1864tll c1864tlr (by decide +kernel) c1864tll_closed c1864tlr_closed
theorem c1864trl_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trl.values = true := by
  decide +kernel
theorem c1864trr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864trr.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272478794850162) c1864trl c1864trr (by decide +kernel) c1864trl_closed c1864trr_closed
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 2) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127401615102314) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 10085355217
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034f0cdfcfc3fff000307ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccf8ff3e000cc3cf23c0f803323cf34ffcd0c3c8fc3e
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 10149355217
noncomputable def c1866tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x6f62bddb76dd000000000032016f62ba4b76dd06f62bdda92dd06f62b00076dd06f62b1db76dd0000f996ed47c8000f9b6ed47c8000f9b52547c8000000000018001dab00000180000f900ed47c86f62b1da92dd0
noncomputable def c1866tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xedb6ed4975000000006438200007dda8fb6500007a4a8fb65000071da8fb65000ed96ed49753b7b100edbb2d3b7b196edbb2d000ed00003b2d00000b525491d0000000ed491d3b7b1b525bb2d3b7b1b6edbb2d
noncomputable def c1866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2750235137) c1866tll c1866tlr
noncomputable def c1866trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x3b7b1b6ed45be000ed951f6ed23b7b100ed45be00007dda92ca63b7b1b52545be3b7b196ed45be00007a3ed469200007a4a92ca6000ed0000058e000009524938200000b52493820000700003692000071da92ca6
noncomputable def c1866trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1dbd1db76a4701dbdddb76a4700007dda92a370000700076a3701dbda4b76a47000001da9248300000951f6a1f01dbddda8f8da01dbda4a8f8da01dbd1da8f8da00000a4a9248300000b51f6a1f
noncomputable def c1866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1020945985234) c1866trl c1866trr
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2108179330) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 4 5 0xb6edb96edb00edbb525bddb761db76a4b76b51f6951f600076b6ed496ed4a3ed400ed4b5254dda921da92a4a92dda8f1da8fa4a8f0000300000), (unpackWindows 5 4 5 0x1dbd3b7b1000ed0000700000), c1866t⟩
theorem c1866tll_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tll.values = true := by
  decide +kernel
theorem c1866tlr_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tlr.values = true := by
  decide +kernel
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2750235137) c1866tll c1866tlr (by decide +kernel) c1866tll_closed c1866tlr_closed
theorem c1866trl_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866trl.values = true := by
  decide +kernel
theorem c1866trr_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866trr.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1020945985234) c1866trl c1866trr (by decide +kernel) c1866trl_closed c1866trr_closed
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 3) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2108179330) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 10213355217
noncomputable def c1867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f334f3cd03037fff000304f0cdff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c03f3000cc00f303fccfc3e3ccf83cf200cc830f23c0f8ff3e
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1867t⟩
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  decide +kernel
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  decide +kernel
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 10405355217
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3340ccdfffc000c103307f0f0ff3c03330000c3f0300fcc3f3f0
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf33e3fcf803030f3c8f03e3ff3403320c3c80c3e
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 2) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 10533355217
noncomputable def c1869tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x21d5c345169f600001d745145a7d8000075c345169f6000075700345a7d80021d5c00d169f600007570d145a7d80001d5c000369f600087570000da7d81d8532c0000003000000000000000c0001cf2c0000003000000170000da7d8000075c00d169f60
noncomputable def c1869tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x7614cb45145145a000000000000c4011e14cb0d145145a1d8532c3451451681e14cb45145145a1d8532c0003451681e14cb00345145a1d8532c00000d16800875745145a7d8078532c00000d1681e14cb0000d145a1d8532c00d145168
noncomputable def c1869tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 516569760702304) c1869tlll c1869tllr
noncomputable def c1869tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1e14d145145a2d01d85345145168b407614c345145a2d21d85300345168b401e14c345145a2d21d8530d145168b487614c000345a2d00785300345168b401e14c000345a2d01d85300000368b487614c00000da2d01d8530000d168b407614c00d145a2d
noncomputable def c1869tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x69f6981c0800073c000000b0e00001d45169f6974000875145a7da5d0000000000c41c08000074345a7da5d00021d0d169f697400087400da7da5d00000000369f697400007400da7da5d0000070d169f697400001d145a7da5d
noncomputable def c1869tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 609697688594962989) c1869tlrl c1869tlrr
noncomputable def c1869tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127268470970925) c1869tll c1869tlr
noncomputable def c1869trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1d8400da7d36a0001e10d169f4da8021d8400000d36a00000745a7da8588000075169f6a1620001e100369f4da800002000da31d520000070da7da8588000001a7da61d220000070000033c4800000000da6171e00021d0000da84c8000074369f6a162
noncomputable def c1869trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1d0036985e1800087400da6178601d8530d145a2df801e14d145168b7e01d85345145a2df801e14c00d168b7e01d85300345a2df801e14c000368b7e0001e145169f4da8001d85145a7d36a01d8530000da2df801e14c345168b7e
noncomputable def c1869trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 519258419745642) c1869trll c1869trlr
noncomputable def c1869trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x1e100345a613c001d8400d16984f0000070000da60fc001d8400036984f0087610000da613c000875145a617860000000da7da200c00001d145a6178600001d0d16985e18000874345a6178600001d4516985e18000001169f6981f
noncomputable def c1869trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x845a7da61dc000850000368c7f0000000da7da61dc000020369f6987700000045a7da61dc001d8514516984f00876145145a613c021d8434516984f0001e10d145a613c001d8434516984f0001e145145a613c00002000da7d46b
noncomputable def c1869trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 9526443840542799) c1869trrl c1869trrr
noncomputable def c1869tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1938198763398) c1869trl c1869trr
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 609697614421560078) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 6 0x45169f0d169f00369f45a7da0da7da45145a0d145a00345a0000da4514510d14510034510000d1000003000000), (unpackWindows 12 4 6 0x87610007610001e100021d00001d21d85301d8530078530001cf000008000007000000), c1869t⟩
theorem c1869tlll_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tlll.values = true := by
  decide +kernel
theorem c1869tllr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tllr.values = true := by
  decide +kernel
theorem c1869tll_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 516569760702304) c1869tlll c1869tllr (by decide +kernel) c1869tlll_closed c1869tllr_closed
theorem c1869tlrl_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tlrl.values = true := by
  decide +kernel
theorem c1869tlrr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tlrr.values = true := by
  decide +kernel
theorem c1869tlr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 609697688594962989) c1869tlrl c1869tlrr (by decide +kernel) c1869tlrl_closed c1869tlrr_closed
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127268470970925) c1869tll c1869tlr (by decide +kernel) c1869tll_closed c1869tlr_closed
theorem c1869trll_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trll.values = true := by
  decide +kernel
theorem c1869trlr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trlr.values = true := by
  decide +kernel
theorem c1869trl_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 519258419745642) c1869trll c1869trlr (by decide +kernel) c1869trll_closed c1869trlr_closed
theorem c1869trrl_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trrl.values = true := by
  decide +kernel
theorem c1869trrr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trrr.values = true := by
  decide +kernel
theorem c1869trr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 9526443840542799) c1869trrl c1869trrr (by decide +kernel) c1869trrl_closed c1869trrr_closed
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1938198763398) c1869trl c1869trr (by decide +kernel) c1869trl_closed c1869trr_closed
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 3) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 609697614421560078) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 10661355217
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x304f0cdfcfc3f0f0ff3c3fff00fcc03330fccc00c30000c3f030ff0c3ff30
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f3fcf8fc3e3ccf803033c0f830f20f3c8ffcd3f334f3cd00cc80c3e
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 2) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
noncomputable def c1871M : Machine 4 := unpackMachine4 10725355217
noncomputable def c1871tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc56f7bdf63315edef7d8cc56000df63315806f7d8cc5637bdf60ed9bdf6dd03b67b7db7400098076dd000000000600ed580001803b6637db740009db76dd0
noncomputable def c1871tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e636dbecb40000edbb4d6e6237becb5b98bdefb2d6e63b7becb40006ec820101da000ecb7315eedb7d8cc563b6df63315bedb7d80000000c805b98806fb2d
noncomputable def c1871tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510560552920) c1871tll c1871tlr
noncomputable def c1871trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b72fb6e368edceedb8da0001bb52678076db76ca23b723b6e3680038003692000fbb21a4800059043820001bb6ed34000006438201da00016380000ed499e
noncomputable def c1871trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xedcbdf6a473b73b7da91c0038076a37000f6dda8dcedc8df6a476e63b7d97b9b98db765ee6e6201d97b9b988df65ee6e62f7d97b80005b76403
noncomputable def c1871tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31875484134) c1871trl c1871trr
noncomputable def c1871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31875513165) c1871tl c1871tr
noncomputable def c1871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xddb6fb6c76ddb76dbecf7d86fb0076b6dfb7bdef78def00dfbb200018000), (unpackWindows 5 3 5 0x1db96e6203b40038000), c1871t⟩
theorem c1871tll_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tll.values = true := by
  decide +kernel
theorem c1871tlr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tlr.values = true := by
  decide +kernel
theorem c1871tl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510560552920) c1871tll c1871tlr (by decide +kernel) c1871tll_closed c1871tlr_closed
theorem c1871trl_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trl.values = true := by
  decide +kernel
theorem c1871trr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871trr.values = true := by
  decide +kernel
theorem c1871tr_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31875484134) c1871trl c1871trr (by decide +kernel) c1871trl_closed c1871trr_closed
theorem c1871t_closed : every (GhostNGram.checkLocal c1871M c1871S 2) c1871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31875513165) c1871tl c1871tr (by decide +kernel) c1871tl_closed c1871tr_closed
noncomputable def c1871 : VerifiedNonhalting4 := ⟨c1871M,
  GhostNGram.check_neverHalts c1871M c1871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1871t_closed)⟩
noncomputable def c1872M : Machine 4 := unpackMachine4 10789355217
noncomputable def c1872tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xec5637bdf63315bdef7d8cc5601bdf63b15806f7d8cc5637bdf60079bdf6dd0cc56000df600098076dd000000000600ed5800018001e637db743b1580037d8
noncomputable def c1872tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x190e080006ec83823f62f7becb40000edbb4d000efb6ed34f988defb2d3f6237becb4f98806fb2d0000000c8040768003b2d3f6201becb4f98bdefb2d
noncomputable def c1872tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4060285433816) c1872tll c1872tlr
noncomputable def c1872trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3e6201d97b8fd880765ee01f2fb6e36807ebedb8da000efb52798003db76ed201f23b6e3680000ed499e01da00016380038003692000f6ddb28807e8edb8da
noncomputable def c1872trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7cbdf6a4701faf7da91c0038076a3701f237da91c07e8df6a47000efb527d80005b764033f6237d97b8f98bdf65ee3f62f7d97b80005b76a1f
noncomputable def c1872tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071743198702) c1872trl c1872trr
noncomputable def c1872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116212610) c1872tl c1872tr
noncomputable def c1872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xfb6c76ddb767bec37d803b3def1bde01bc0018000), (unpackWindows 7 3 5 0x3f407c9fb13e6203b40038000), c1872t⟩
theorem c1872tll_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tll.values = true := by
  decide +kernel
theorem c1872tlr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tlr.values = true := by
  decide +kernel
theorem c1872tl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4060285433816) c1872tll c1872tlr (by decide +kernel) c1872tll_closed c1872tlr_closed
theorem c1872trl_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trl.values = true := by
  decide +kernel
theorem c1872trr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872trr.values = true := by
  decide +kernel
theorem c1872tr_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071743198702) c1872trl c1872trr (by decide +kernel) c1872trl_closed c1872trr_closed
theorem c1872t_closed : every (GhostNGram.checkLocal c1872M c1872S 2) c1872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116212610) c1872tl c1872tr (by decide +kernel) c1872tl_closed c1872tr_closed
noncomputable def c1872 : VerifiedNonhalting4 := ⟨c1872M,
  GhostNGram.check_neverHalts c1872M c1872S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1872t_closed)⟩
noncomputable def c1873M : Machine 4 := unpackMachine4 10853355217
noncomputable def c1873tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccd3c3340ccdfffc3fcf0fcfc000c1ffcc3f3300fcc3fc30000c3f0300ccc3f0f0
noncomputable def c1873tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f0300cff3e0000c03033f0f8f03e030f830f23ff3403320f3c8f33e
noncomputable def c1873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1873tl c1873tr
noncomputable def c1873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1873t⟩
theorem c1873tl_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tl.values = true := by
  decide +kernel
theorem c1873tr_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873tr.values = true := by
  decide +kernel
theorem c1873t_closed : every (GhostNGram.checkLocal c1873M c1873S 2) c1873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1873tl c1873tr (by decide +kernel) c1873tl_closed c1873tr_closed
noncomputable def c1873 : VerifiedNonhalting4 := ⟨c1873M,
  GhostNGram.check_neverHalts c1873M c1873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1873t_closed)⟩
noncomputable def c1874M : Machine 4 := unpackMachine4 10981355217
noncomputable def c1874tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00304f0cd0ffc033f0fcfc3fff00f3c030f0fc3c03330000c3f0300fcc3fcf0
noncomputable def c1874tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f00cccf33e3fcf80f333c0f830f20f3c8ffcd3cf340fcd00cc80c3e
noncomputable def c1874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1874tl c1874tr
noncomputable def c1874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1874t⟩
theorem c1874tl_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tl.values = true := by
  decide +kernel
theorem c1874tr_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874tr.values = true := by
  decide +kernel
theorem c1874t_closed : every (GhostNGram.checkLocal c1874M c1874S 2) c1874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1874tl c1874tr (by decide +kernel) c1874tl_closed c1874tr_closed
noncomputable def c1874 : VerifiedNonhalting4 := ⟨c1874M,
  GhostNGram.check_neverHalts c1874M c1874S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1874t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
