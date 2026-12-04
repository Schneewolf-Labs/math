import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c89M : Machine 4 := unpackMachine4 5240643277
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c940000e0bb25000038201e43c55ca64a38003c21b458000f0863d90f15729eee401e2d523d9000050c3ee401e2d522c4000018000000000601474000018001e400014300000003201
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23dd8f1593bb47a000e58c0038003913b458000100e568800060f01f63c564eed1ee2aedcadcac000e38a5688078eb23c9401e2a7bb250078a9e000f8abb72a4a38000403
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c540018000), (unpackWindows 15 3 5 0x168f63dd80fbdcad1ecbbb91f7201e52b46d16764a3c95251c0038000), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 2) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 2) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 7800643277
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x750a000007024546837193965f51a0dc64e59696840003708400000000c40150a1c0003708401d40dc64e295115000dc6991151a0003164c7d468000c59316848000003000000000000c00a1c800000300007500000283077d400371a64
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1df0dc6543b45444371950edf5110dc6543b51a4c0000303d428700000803696840000200c00070000d4137d46800034dc877d47193916a4546800034dc8000771939f521d42800dc647946960000213251151c64e45a9469600371986
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3213058) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 6 0x37037190000c0000), (unpackWindows 14 3 6 0x6968401df7d469151a51a5877d45115001d47d44515111d42942870001c0000), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3213058) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 10360643277
noncomputable def c91tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24a38003c213ee401e2d537b90078b540000000c804079000050c000000006014740000180b75000006037b9000cb54
noncomputable def c91tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x372b0000eb23c940000e0800000643823c9401e2a78fb90f1575901e43c55ca4fb90195759dee40655d677b90f15759
noncomputable def c91tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2572282772513) c91tll c91tlr
noncomputable def c91trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x372b0078af63ef78abb72b7bde2aedcadcac000e388003e2aedca01f6cabb728fbdb2aedcadef6cabb72807de2aedca
noncomputable def c91trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef63c564ec07d8f1593b3ef63c564ecfbd819593b95ba000100e568800060f000e000e44f7bd819593b
noncomputable def c91tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2517790360579) c91trl c91trr
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3791113996998) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3c0f15032a00300018000), (unpackWindows 12 3 5 0x95bbbdecfbd80fbdcadbdc8fb900f23c95251c0038000), c91t⟩
theorem c91tll_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tll.values = true := by
  decide +kernel
theorem c91tlr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tlr.values = true := by
  decide +kernel
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2572282772513) c91tll c91tlr (by decide +kernel) c91tll_closed c91tlr_closed
theorem c91trl_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trl.values = true := by
  decide +kernel
theorem c91trr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91trr.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 2) c91tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2517790360579) c91trl c91trr (by decide +kernel) c91trl_closed c91trr_closed
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 2) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3791113996998) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 11640643277
noncomputable def c92tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x50a1c00037085f510000321607df50000c2a1000000000c401007500000283077d400371a5c0000000000c00a1c8000003002a32000000c01f7d400371a5c
noncomputable def c92tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7d42800008cc80000003107021d42800dc5c79f50a0037171e1df5003217105f7d400c85c4100750371738a477d40dc5ce297df50371738a4750a00000702
noncomputable def c92tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 354742823869473) c92tll c92tlr
noncomputable def c92trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x50a1c0000200df51a0000d3721d42800dc5e39f50a0037178e0077cc85c7d4877df32171f520077dc5ce7d4877df71739f527df7dc5ce7d49f7df32171f52
noncomputable def c92trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7df7c032151cc77d400c6106b7df50031841ac77df00c854731df7c371750edf7df0dc5d43b51a4c0000303c00070000d4130077c371750edf51a0003184f
noncomputable def c92tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 354742823815171) c92trl c92trr
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31968173906) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xc8400dc0dc5c000c0000c0000), (unpackWindows 13 3 6 0x142a37df7c77df0077df51a7df5077d400751f50a1d42942870001c0000), c92t⟩
theorem c92tll_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tll.values = true := by
  decide +kernel
theorem c92tlr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tlr.values = true := by
  decide +kernel
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 354742823869473) c92tll c92tlr (by decide +kernel) c92tll_closed c92tlr_closed
theorem c92trl_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trl.values = true := by
  decide +kernel
theorem c92trr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92trr.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 2) c92tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 354742823815171) c92trl c92trr (by decide +kernel) c92trl_closed c92trr_closed
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 2) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31968173906) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 20600643277
noncomputable def c93tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x3100542870000dc2145f5000dc6991f7d400371a645115000006a11151a0003564c7d468000d5931a1c8000003000000000000c00a1c800000300007500000283077d400371a64
noncomputable def c93tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1d42800dc6479151a0037191e1d42800001c09151a000007020000000c41c0877d40dc64e6945f50371939a5f51a00084e5900750371938a5151a00084e5951150371939a5f7d40dc64e69
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 359020611296289) c93tll c93tlr
noncomputable def c93trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1df50084e45a917d40213916a45f7dc64e7d49f7df71939f5251150084e45a801df71939f525117dc64e7d49151171939f5251a58000084d8000771939f527d445c64e7d4877df71939f52
noncomputable def c93trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x45444002150edf5110008543b1df7c371950ed17df0dc6543b7df7c371950ec00070000d4130077c371950ed4687000008037d46800034dc942870000080351a4c0000343d445f0dc6543b
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 553964916674922) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 550966998276382) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x210037037190000c0000), (unpackWindows 19 3 6 0x1f7df45f7c77df5117c01df7d469151a7df5117d41df51445400751f51145444750a51a1d42870001c0000), c93t⟩
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tll.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlr.values = true := by
  decide +kernel
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 359020611296289) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trl.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trr.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 553964916674922) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 550966998276382) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 23160643277
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24a38003c21958e000f0877b90078b54dee40002dd0000000320101e400014337b9000db54000000006014740000180b1d00000600fb90078b54
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf250078a9edcac01e2a78f250000382dcac0000e080000064382dee43c55d64fb9001d7593ee406d5d677b901b57593ee43c55d677b9001d759
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32496506665) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfbd83aedcadef60ebb728fbde2aedcadef78abb72807d83aedcadef6dabb728003e2aedcadcac0036b1807db6aedca3ef6dabb72807de2aedca
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfbd801d93bdef600764ec07d8f1593b3ef63c564ef7bd8f1593b000e000e44cfbd81b593b928e000100e563800040395a20001a3f7bd81b593b
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3791113959650) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3791113948854) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7403c0f15036a00340018000), (unpackWindows 12 3 5 0xdef67dec07dee56dee47dc80791e4a958f251c0038000), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32496506665) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3791113959650) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3791113948854) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 24440643277
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x142870000dc2151a1c00037085f5100003606451f5000006a3000000000c401007500000283077d400371a5c0000000000c00a1c8000003006872000000c01f7d400371a5c
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5108000008cd80000003107021d42800dc5c79f51a0037171e7d44000233a04750a000007021df50371739a547d40dc5ce697df50371739a5f51a00000702
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2010275761705) c95tll c95tlr
noncomputable def c95trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x142870000080351a1c0000200d47df71739f527df7dc5ce7d49f51a0000d3720077dc5ce7d49f51f71739f5251f5008ce7d09f7d402339f420001dc5ce7d4877df71739f52
noncomputable def c95trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7df50035941adf51a0003594f1df50035941ad47d400d6506b51f7c371750edf7df0dc5d43b0001c0003504c01df0dc5d43b1df7c371750edf51f0008d43b
noncomputable def c95tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 359072150850831) c95trl c95trr
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 131752453709634) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x8c00dc0dc5c000d0000c0000), (unpackWindows 16 3 6 0x7df7d47df1df7df51f0077df51a7df5147d41df5001d47d440750a51a1d42870001c0000), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2010275761705) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95trl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trl.values = true := by
  decide +kernel
theorem c95trr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95trr.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 359072150850831) c95trl c95trr (by decide +kernel) c95trl_closed c95trr_closed
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 131752453709634) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 2683843277
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc304c0c1f030430c1f003000c1000c0c0303003300c1
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2cccc8f332fcccbc33200ccb033230cc83332
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33eff3c8033ec0cfb3cf2333cbccf20f3c8fcf2
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30f0cc3f330f3cc3cf0c30c00c30c3cc30ff0c3
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 7807043277
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x332000cb00320c30400c1c030730c1c0c30c00c00c30000c000c0c030c0030c30c
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f0f30f3cc3c330f30c30330cccc30c00f033e30cfb00f230cc800f200cf830c3
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197426) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 2) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 2) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197426) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 20607043277
noncomputable def c98tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333030c30c30c00c000c0c03000030030c
noncomputable def c98tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccb003200ccb30c10030700c10c3040032
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c98tll c98tlr
noncomputable def c98trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc33e0c00c033e003cb00f2000fb033e
noncomputable def c98trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fc3cc3cf30f0cc30c30f30c30330cccc3
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196803) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c98t⟩
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  decide +kernel
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196803) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 66243297
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30cf32fcc8003c30433200c300c0307332
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 66251337
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0cd0ccb00c00c0c3000300c1
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 95059337
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x4301c33300ccc333ccc3c33303cc0c3000c30300cc33f0
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc3300c30e000cf0300c830d0334fc133043c10034332
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 127059337
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x301cf30001cc3300c0c330cccfc0f30c3c0c3000c3030ccc000c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc33c0c33e300c0c300c830d0334fc133043c10034332
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 72667337
noncomputable def c103t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc300380320cc830e33040010304c3000c3030c0300cd
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c103t⟩
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  decide +kernel
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 79067337
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cc800e000c0c100c0c30c0300cd
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 88667337
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf30001c03330cc330f30c3c0c3000c3030ccc33f0
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0c30e300cf0300c83323304fc1033400e
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 95067337
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cc800e000c0c100c0c30c0300cd
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 104667337
noncomputable def c107t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3033433200f8c0100c0c30c0300c1
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c107t⟩
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  decide +kernel
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 111067337
noncomputable def c108t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300ccc30cc803e0cf80c13304c3000c3030c0300cd
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c108t⟩
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  decide +kernel
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 127067337
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330c33200f80c3c0300c100c0c3000300cd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1346275337
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c332330c0c100c0c30c0300cd
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 5186275337
noncomputable def c111t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc8003330c0c100c0c30c0300cd
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  decide +kernel
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 7746275337
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c332330c0c100c0c30c0300cd
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 11586275337
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cc8003330c0c100c0c30c0300cd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 14146275337
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc332330c0c100c0c30c0300cd
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 20546275337
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcfc300fc3320f040cd330f3cccc330cc03c003030c0f30c0300c1
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 21826275337
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc332330c0c100c0c30c0300cd
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 24386275337
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc332030ccc3c0300c100c0c3000300cd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 66291337
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc303040cd0ccb00c00c0c300cc330c
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 95099337
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3333cccfc300ccc333303cc0c3000c30300cc30f0
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3000cc033c0c0320cc8fc10304cc1033430e
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 127099337
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cccf3030c003300ccc30f30c3c0c3000c3030ccc33f0
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3300cf03030c0320cc8fc10304cc1033433e
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 66307337
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30334332c03003030c00c1
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 66315337
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c303330c0cd03043c10ccb0ccc03330c03c003030c0f300fc33cc
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 66331337
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc303040fd0ccb00c00c0c300030c0c
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 72747337
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7cc1c304cc103f700cc004c3000c3030f0c00c1
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33c3bf0ef00cc0ef038f32f0c8332fcc830e
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 79147337
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3040fdc3f700c00c0c30f0c00c1
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3f03b003330ff320ccb3323cc8c0e
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 88747337
noncomputable def c126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ccc33f30c3c33f0f0c333000c303030c0f30
noncomputable def c126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7fc100f4c3d3307cc1cf300010304fc1
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c126tll c126tlr
noncomputable def c126trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf038f32fcc8c0e30cbc3233f7cfd00c8332
noncomputable def c126trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc3f00cf033c3bf0e300ff03
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c126t⟩
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tll.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tlr.values = true := by
  decide +kernel
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126trl.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126trr.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 104747337
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc303f433230fbc0100c0c30c0300c1
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 111147337
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cc1f3040fdf0c300c00c303030c00c1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfbc03330c33e0cc8c3ef0f8f3e
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 5186355337
noncomputable def c129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3040fdc3f700c00c0c30f0c00c1
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f330fcc3303ff320ccb3323ccb003
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 7746355337
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f4332330f00c00c0c3000300c1
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 11586355337
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003330c00f03040fd00c0c30c030332
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 14146355337
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff3f4332330c0c103f7c3000c0c30c030cfd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 20546355337
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f03f4332330f30c033033000c0c30c0300c1
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 21826355337
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc332330c0c100c0c30c0300fd
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 24386355337
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0ff0f0c332330cc3f030730c033033000c0c30c0300fd
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 66371337
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc303f40c10f04332c33300ccc30f3000c0c300fc33cc
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 66379337
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0c0fd03043c10ccb30cc330f3000c0c30c0333cc
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1346387337
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0cc83f2330c0c100c0c30c0300fd
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 5186387337
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f230ccbc33200cc8c0fdf03f70332003f400c1c03073030000c030303003300fd
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cfcc33cf0cff003f30c33003c30cfc000cf3f2fcfc833f230fcbc3f2ccfc830c3
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 7746387337
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333c0fd0cc83f20c3330c00c0c30c0300c1
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 9026387337
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf303cf0f0fc833203c8cc30cf40c100f700c00c0c30cc300fd
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 11586387337
noncomputable def c142t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f333c0030cc83f2330f30c030433000c0c30c0300fd
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c142t⟩
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  decide +kernel
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 14146387337
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330ccff03f43320fc8c0cf03000c00c0c30c0300c1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 20546387337
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3330cc330f3000c0c300cc300c
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcfc333fc3f203040fd0cc8cc3
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 21826387337
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcfc333fc3f20ff4332330c0c1c3333ccc03003030c0f30cc300fd
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 24386387337
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf300ccc3303cc3cc300c00c0c300cc330c
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0ccff0ffccc303f43320fc83c3
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 1) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 66395337
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30f0c0c103f4332c03330c00c0c300cc00cc
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 2635843357
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccbc320ccb032f30403230cb0c1f0040c1c004030c0c300c3004cc1
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccc3f30cc033c3bf0ef00c30e303bc0e003bf3203cb0f2c03b30e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 1) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 7755843357
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc03330c00e0cc80f20c38cc130040c1c030030c0c000c0004032
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 15435843357
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32c0cbcc100c8332c307c01030700c00c30303004cc1
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30cc3f300cf0efc38cc30c38c0ef03800e03cb0f2c03b30e
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 20555843357
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc10c04f01cf330cc0f30c01cc333f0c03333000c3030c3c00cc
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff3cfccff3f0cf03330cc3f0c383f200383323f0403203c8c03
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 85443357
noncomputable def c152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30cc800e3004030c0300c1
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  decide +kernel
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 88643357
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1300730cc3333ccc3c33f000c3030ccc300c
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0c30e300cf0300c83320304cc13f0400e
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 95043357
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c00e000c0c100c300c3004332
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 101467357
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3033433200f8c0100c0c30c0300c1
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 101515357
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccc03330cc3300f000c0c303cc03f0
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc300f8303330c0cd3c040c10f04332
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 101547357
noncomputable def c157t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc330fbc3e0cc8cfdf3f403e0304c01f007c3000c0c30c0300fd
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c157t⟩
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  decide +kernel
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 101595357
noncomputable def c158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30043cccf300ccc03330cc3333f0c3c0cf0ccc0030c0c0c303cc0ff0
noncomputable def c158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc3330c3c3300c03e0cf8f0300c80fd0ff4cc13c040c13f04332
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 769) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tl.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 1) c158tr.values = true := by
  decide +kernel
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 769) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 2667843357
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80c13307cc1c004c0100c3030c033c01
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f03cf3efcfbc0330fbc3e33cbcf200f833e
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 1) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 15467843357
noncomputable def c160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320cc8cc1f304c323007c0100c3030c0300c1
noncomputable def c160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fff3ef00ccc3f0f833ef3c803e30f8f3e
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c160t⟩
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tl.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 1) c160tr.values = true := by
  decide +kernel
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 117443357
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30cc80c10f0403e30070cccf3300c00c00f0cc30f01
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 120643357
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30cc803e3004030c0300c1
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 7803843357
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc013c073cccc330cc00073f0003333000c3030c3c300c
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3ccc3300cf033f0c0f200f80323304fc10cc833e
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 20603843357
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3013c073cc03330cc30073f0c03333000c3030c3c330c
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfccc3300cf033f0c0f200f80323304fc10cc833e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 127043357
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x130070cc0c3330ccf333f0003333000c3030c3c300c
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cfc3300cf03030c33200f8fc10304cc100c833e
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3841) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3841) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 2635843377
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304c32f0c80c1c30700c00c3030c004cc1
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3303ff0ef00ccc30c3b30efcc80f2c3c8f0e
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 1) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 15435843377
noncomputable def c167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc8f32f0cb03230c833233040c1c30700c00c3030f007cc1
noncomputable def c167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc330ffc03fc38c03330c30ecc38c0e03cb0f2f038f0e
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c167t⟩
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tl.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 1) c167tr.values = true := by
  decide +kernel
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 85443377
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0c003300c30330f000c3030ccc33f0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8fc1ff04cc1c3333cc0307cc1
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c3bf32f0c83323cc800e
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff03300fc033c0ccc3
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 1) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 88667377
noncomputable def c169tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x1c00730cc3333ccc3c33f000c3030ccc300c
noncomputable def c169tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037fc1003700d3307cc1f0040c1c304fc1
noncomputable def c169tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3073) c169tll c169tlr
noncomputable def c169trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03bf32003b00e0ccb332c0c8c32f0c8f32
noncomputable def c169trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ff03330fcc3300fc03cc38f0efc38f03
noncomputable def c169tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c169trl c169trr
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c169t⟩
theorem c169tll_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tll.values = true := by
  decide +kernel
theorem c169tlr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tlr.values = true := by
  decide +kernel
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3073) c169tll c169tlr (by decide +kernel) c169tll_closed c169tlr_closed
theorem c169trl_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trl.values = true := by
  decide +kernel
theorem c169trr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169trr.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 1) c169tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c169trl c169trr (by decide +kernel) c169trl_closed c169trr_closed
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 88715377
noncomputable def c170tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c304cf0c00304cc0cf3fc0c00c30c33ccf0f3cc3c0f0f30c00030f00c00c30f0cc3c3f0
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc33fc0c30c33f00c00033c00cf3030cc383c3200cc80c0d3cf04ffc10c0c83f0e
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c170t⟩
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 88747377
noncomputable def c171tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33300ccc330f000c3030ccc33f0
noncomputable def c171tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f7fc100f7cc100040c13304fc1
noncomputable def c171tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c171tll c171tlr
noncomputable def c171trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3bf320c3833200c8c32f0c8f32
noncomputable def c171trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0fcc33f0ff03300fc033c0ccc3
noncomputable def c171tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c171trl c171trr
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c171t⟩
theorem c171tll_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tll.values = true := by
  decide +kernel
theorem c171tlr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tlr.values = true := by
  decide +kernel
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c171tll c171tlr (by decide +kernel) c171tll_closed c171tlr_closed
theorem c171trl_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trl.values = true := by
  decide +kernel
theorem c171trr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171trr.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 1) c171tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c171trl c171trr (by decide +kernel) c171trl_closed c171trr_closed
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 1) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 88795377
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f0f33c3c33033cc3cf30330c3cc30000c0c030f00c0c330
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc304cf0c0300400c103030cc0cf3fc0000c30030c30c
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246768) c172tll c172tlr
noncomputable def c172trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3830320f0c803323ff040c3d0f304fcc13cf040032
noncomputable def c172trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf30cff030030c30c30f00cfc030fc3830033c00cf303
noncomputable def c172tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c172trl c172trr
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246768) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172trl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trl.values = true := by
  decide +kernel
theorem c172trr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172trr.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c172trl c172trr (by decide +kernel) c172trl_closed c172trr_closed
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 7775043377
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03000cc030c0cccc30f000c30300cc33f0
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbfc100c8c323307cc1c3333cc0304fc1
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cf0efc38003303bc0e3ccbf32003830e
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fff0c00f303fcc33c0ff03330cfc3
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 1) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 1) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 9055043377
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf30f3cc0c330f0cc00f30330c3cc30000c0c030f00c00330
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc304cf0c0000400c130030cc0cf33c3c3f0f3fc0c30c
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246000) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30e0cc3830320f0c803323cf04ffc1033043cc13f3040032
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303cff030c30c3cc30f00cfc030c00cf0030300cf303
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246000) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 20575043377
noncomputable def c175tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330cc3c33f0c03333000c30300cc00f0
noncomputable def c175tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc13307cc10f073ccc330cccf3300c1
noncomputable def c175tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c175tll c175tlr
noncomputable def c175trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c38f0efc38f3230cbc320ccbf32
noncomputable def c175trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcfc3fc0ccc3f30ffc3
noncomputable def c175tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c175trl c175trr
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c175t⟩
theorem c175tll_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tll.values = true := by
  decide +kernel
theorem c175tlr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tlr.values = true := by
  decide +kernel
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c175tll c175tlr (by decide +kernel) c175tll_closed c175tlr_closed
theorem c175trl_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trl.values = true := by
  decide +kernel
theorem c175trr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175trr.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 1) c175tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c175trl c175trr (by decide +kernel) c175trl_closed c175trr_closed
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 1) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 21855043377
noncomputable def c176tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0c133c3000c133033cff030030c30cf33c3cf30f03c3cc30000c3c030f0cc3c3f0
noncomputable def c176tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30c0c3f3fc0cfc033cc0c30c30fc3803320cc3830323cf04ffc10f0c8f003
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c176t⟩
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  decide +kernel
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 2667843377
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323307cc130cb00100c3030c0300c1
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03330cf3e33cbcf20cfbf3e
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 1) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 15467843377
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbcc130cbc32f0040c100c3030c030cc1
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffcfbc03330c33ef3c8c3ef0f8f3e
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 117443377
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3040c13307cccc330ccccf3330ccfc300c03c0030c0c3330c3c00cc
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0fcc33f0ff03fcfbc03330c33e3ccbf32f0c8fc1ff04c320cc8f3e
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 120795377
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc13c30400cc30c30cf0c03333c3f0f3fc3c0f0000c3c030f33c0c00c
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc300f0cff033c00cf3030c30c03320ccf830323ff040cfd0f0c83f3e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 14203843377
noncomputable def c181tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30033ccf0f0fc3cff0f0cc3cf30000c3c030f30c3c0f0
noncomputable def c181tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcc13fc3000c13c304f30c33030fc0c30c30cf0c
noncomputable def c181tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c181tll c181tlr
noncomputable def c181trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3e0c0f83c3e0ccf803323ff0430320f0c803f2
noncomputable def c181trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff0c30c3cc30c3fcf303033f8f0033f00cff03
noncomputable def c181tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c181trl c181trr
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c181t⟩
theorem c181tll_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tll.values = true := by
  decide +kernel
theorem c181tlr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tlr.values = true := by
  decide +kernel
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c181tll c181tlr (by decide +kernel) c181tll_closed c181tlr_closed
theorem c181trl_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trl.values = true := by
  decide +kernel
theorem c181trr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181trr.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 2) c181tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c181trl c181trr (by decide +kernel) c181trl_closed c181trr_closed
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 2) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 7807043377
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3000cc03030cccc30f000c30300cc33f0
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8fc1ff040320304cc1fc330cccf33cc1
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300c33e3cfbf3e00f8c3e0cc8f32fccbc3e
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ffc3033cccf330fcc33c0ff03030cfc3
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 9087043377
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0f33c0c3f0f0fc3c0f0000c3c030303c0ccf0
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c100c0400c13c3040f0c30030030c30c30cf0c
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3e00cc8333e03cf80c320ff04ffc10c0c83c32
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c0cc30f30cff030cc0cf3030fc0c30c3
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 20607043377
noncomputable def c184tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3000cc03030cc3c03f000c3030ccc33f0
noncomputable def c184tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff07cc10f04fc1ff300c10f333cc3f30cc1
noncomputable def c184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c184tll c184tlr
noncomputable def c184trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cf3efcf8c033ccbf3230cbc320cc833e
noncomputable def c184trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffff0c0ff33ffcc3fc0c0c3330cfc3
noncomputable def c184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c184trl c184trr
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c184t⟩
theorem c184tll_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tll.values = true := by
  decide +kernel
theorem c184tlr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tlr.values = true := by
  decide +kernel
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c184tll c184tlr (by decide +kernel) c184tll_closed c184tlr_closed
theorem c184trl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trl.values = true := by
  decide +kernel
theorem c184trr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184trr.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c184trl c184trr (by decide +kernel) c184trl_closed c184trr_closed
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 2635843397
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb332f304c32f0c80c1c30700c00c3030c004cc1
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc0f300fc03330f30e3c3b0f2fcc80f20c3bf0e
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 7755843397
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3303c00303c830e300c0c1330400c00c3030c030332
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 15435843397
noncomputable def c187tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf32fcc8332f307032ccc80c1c30700c00c3030f004cc1
noncomputable def c187tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3f300fc03330f30e3c3bc0ec3c8c0e0c3bf0e
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c187t⟩
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tl.values = true := by
  decide +kernel
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 1) c187tr.values = true := by
  decide +kernel
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 20555843397
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc133043cc03330cccf303f0cfc00f000c3030c3c300c
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcfc33c0ccc330fc30e300c0f23f043320fc8303
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 1) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 1) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 85443397
noncomputable def c189t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03330ccc10cc830ec03330c00c3030ccc00c1
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c189t⟩
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  decide +kernel
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 88643397
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x730cc3333ccc3c33f000c3030ccc300c
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3300cf03330c3323304fc100c830e
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 95043397
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03330c30e3304332000f00ccc3033000c3030ccc00c1
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 101491397
noncomputable def c192tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330cc3333f03fc300cccc30f000c30300cc0cf0
noncomputable def c192tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc30f343320304cc13f0433e
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c192t⟩
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tl.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 1) c192tr.values = true := by
  decide +kernel
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 101515397
noncomputable def c193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cccf333f03fc300cc3c0cf000c303003c03f0
noncomputable def c193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0cc030c0cf030f3433233043c13f0433e
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c193t⟩
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tl.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 1) c193tr.values = true := by
  decide +kernel
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 101571397
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf30ff0c0330cc33c03f000c3030c3c33f0
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cc033c0ccc30ff433233043c13f0433e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 1) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 101595397
noncomputable def c195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cccf300cc3fc300cc330cf00fc00f000c3030c3c33f0
noncomputable def c195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc30c0cf03330c3320cf8fc133043c10ff4c03
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c195t⟩
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tl.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 1) c195tr.values = true := by
  decide +kernel
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 2667843397
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323307cc130cb00100c3030c0300c1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f300fc03330cf3e33cbcf20cfbf3e
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 1) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 7787843397
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff03cc0333c833e330c0c1330700c00c30303030332
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 15467843397
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbcc1f0c8332f0040c100c3030c030cc1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f300fc03330cf3e30fbc3e0cfbf3e
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
