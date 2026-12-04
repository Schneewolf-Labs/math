import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2122M : Machine 4 := unpackMachine4 6187847337
noncomputable def c2122tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4cb74945158f001d459a45f3000751a6917cc132dd0094563c0194c959a68b0065345669a2c0000000000c00000069a683004cb740009587001d400025f30
noncomputable def c2122tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x194cb00959a744cb75a69158f0001959a69a4c00001a69a699132dd4564563c4cb75645158f132dd6914563c4cb74959158f132dd59a4563c
noncomputable def c2122tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 337400904832572) c2122tlll c2122tllr
noncomputable def c2122tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1a0c51c0800076917e1514cb7400001c080000003147020000000031404000069a0c5016532d145669d194cb59159a746532da45669d000070097e151
noncomputable def c2122tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x132dd45158f6a6532da69a751932dd00958f6a4cb7494563da994cb45669d460000117e1647994cb00001d266532c959a751994cb59a69d46
noncomputable def c2122tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 637032734) c2122tlrl c2122tlrr
noncomputable def c2122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 445075198155380) c2122tll c2122tlr
noncomputable def c2122trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x65a45f4e18065359a44b7e0194da6912df800190097d3864cb75669a3da932dd69a68f6a4cb75a4563da932dd25668f6a4cb75159a3da8065300024b7e
noncomputable def c2122trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb74f2514515b0001da683505cb74f0002515b2dd3c0251456c01d469a68c0f1d4300000240c01d400000c0f00751669a303c00070000d417
noncomputable def c2122trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201515570563331) c2122trll c2122trlr
noncomputable def c2122trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb74f4515916b2dd3da691456cb74f0095916b2dd3c945645acb74f4564515b2dd3d6451456cb74f6914515b2dd3c9591456cb74f59a4515b
noncomputable def c2122trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xb74f69a6916b1d431669a45acb74f59a6916b1d431a69a45ac750c4566916b2dd3da45645ac750c2566916b2dd3c959a45acb74f4566916b
noncomputable def c2122trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201551424885099) c2122trrl c2122trrr
noncomputable def c2122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 201551089258843) c2122trl c2122trr
noncomputable def c2122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 337401240457066) c2122tl c2122tr
noncomputable def c2122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 6 0x6917c025f69a69669a45668959a69159645645158945600959a69159a45159125645a45159145145125144025100025a6830000c0000), (unpackWindows 7 3 6 0x132dd0006401d40194d94cb0001c0000), c2122t⟩
theorem c2122tlll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlll.values = true := by
  decide +kernel
theorem c2122tllr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tllr.values = true := by
  decide +kernel
theorem c2122tll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 337400904832572) c2122tlll c2122tllr (by decide +kernel) c2122tlll_closed c2122tllr_closed
theorem c2122tlrl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlrl.values = true := by
  decide +kernel
theorem c2122tlrr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlrr.values = true := by
  decide +kernel
theorem c2122tlr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 637032734) c2122tlrl c2122tlrr (by decide +kernel) c2122tlrl_closed c2122tlrr_closed
theorem c2122tl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 445075198155380) c2122tll c2122tlr (by decide +kernel) c2122tll_closed c2122tlr_closed
theorem c2122trll_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trll.values = true := by
  decide +kernel
theorem c2122trlr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trlr.values = true := by
  decide +kernel
theorem c2122trl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201515570563331) c2122trll c2122trlr (by decide +kernel) c2122trll_closed c2122trlr_closed
theorem c2122trrl_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trrl.values = true := by
  decide +kernel
theorem c2122trrr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trrr.values = true := by
  decide +kernel
theorem c2122trr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201551424885099) c2122trrl c2122trrr (by decide +kernel) c2122trrl_closed c2122trrr_closed
theorem c2122tr_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 201551089258843) c2122trl c2122trr (by decide +kernel) c2122trl_closed c2122trr_closed
theorem c2122t_closed : every (GhostNGram.checkLocal c2122M c2122S 2) c2122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 337401240457066) c2122tl c2122tr (by decide +kernel) c2122tl_closed c2122tr_closed
noncomputable def c2122 : VerifiedNonhalting4 := ⟨c2122M,
  GhostNGram.check_neverHalts c2122M c2122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2122t_closed)⟩
noncomputable def c2123M : Machine 4 := unpackMachine4 6187847477
noncomputable def c2123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4cfc00c00f0c3c3cfc
noncomputable def c2123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2123tll c2123tlr
noncomputable def c2123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2123trl c2123trr
noncomputable def c2123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2123tl c2123tr
noncomputable def c2123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2123t⟩
theorem c2123tll_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tll.values = true := by
  decide +kernel
theorem c2123tlr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tlr.values = true := by
  decide +kernel
theorem c2123tl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2123tll c2123tlr (by decide +kernel) c2123tll_closed c2123tlr_closed
theorem c2123trl_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123trl.values = true := by
  decide +kernel
theorem c2123trr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123trr.values = true := by
  decide +kernel
theorem c2123tr_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2123trl c2123trr (by decide +kernel) c2123trl_closed c2123trr_closed
theorem c2123t_closed : every (GhostNGram.checkLocal c2123M c2123S 1) c2123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2123tl c2123tr (by decide +kernel) c2123tl_closed c2123tr_closed
noncomputable def c2123 : VerifiedNonhalting4 := ⟨c2123M,
  GhostNGram.check_neverHalts c2123M c2123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2123t_closed)⟩
noncomputable def c2124M : Machine 4 := unpackMachine4 6187847537
noncomputable def c2124tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x8d23000097dc000006596595c5d12c025565b0748c00025f7001744955964b001d200025f300000000000c0000006596430044b6c00095470001755965944
noncomputable def c2124tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x30e38025f84e4e8d20097e1318e348025f84c5230e0097e13900748025f84c478d20097e13138e3800097dc000000000c5010000196431404c8d20097e131
noncomputable def c2124tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 215014652927856) c2124tlll c2124tllr
noncomputable def c2124tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x30e3897e18ce8748c25f8633a8d23097e18ce9230e25f8633a0000190c51c08000025f8571e0001c025f852512db000007020000000c51c09744b00001b26
noncomputable def c2124tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x238e325f8634a1e38c97e18d28c8e325f8634a3a38c97e18d28c3a325f8634a0001c97e18d2801e325f8634a48c8c97e18d28e3a325f8634a
noncomputable def c2124tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199661896506) c2124tlrl c2124tlrr
noncomputable def c2124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199034814777) c2124tll c2124tlr
noncomputable def c2124trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1d9643485c01d255964c0f007499659303c00070000d21748c700000240ce39c000009030005c025f4618b6c7000009031d2300000240c01d200000c0f
noncomputable def c2124trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc38e25564e6738e380255399c748c25564e6748c389559399d230e00954e6738e380000709cc38e00024e5738e380009395cc38e00954e67
noncomputable def c2124trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 620725853494311) c2124trll c2124trlr
noncomputable def c2124trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x32348000931fcc38e65964e6738e399659399c78d200024c7f38e395659399c748c65964e671d2315659399d230e55964e6730e395659399d230e65964e67
noncomputable def c2124trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x238e30097d2871e38c025f4a1cc8e30097d2873a38c025f4a1cc3a30097d2878e348000931fc01e30097d28748c8c025f4a1ce3a30097d287
noncomputable def c2124trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 255988640926847) c2124trrl c2124trrr
noncomputable def c2124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 250199651274343) c2124trl c2124trr
noncomputable def c2124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6395206454142) c2124tl c2124tr
noncomputable def c2124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x25f6596556592556402550002596430000c0000), (unpackWindows 24 3 6 0x8e38ce8e33238c78e338e8cc3a348c8c01e344b6c00178e348e8d23234878d20074805d138e38c38e48c3a348c1d231744b0001c0000), c2124t⟩
theorem c2124tlll_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tlll.values = true := by
  decide +kernel
theorem c2124tllr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tllr.values = true := by
  decide +kernel
theorem c2124tll_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 215014652927856) c2124tlll c2124tllr (by decide +kernel) c2124tlll_closed c2124tllr_closed
theorem c2124tlrl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tlrl.values = true := by
  decide +kernel
theorem c2124tlrr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tlrr.values = true := by
  decide +kernel
theorem c2124tlr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199661896506) c2124tlrl c2124tlrr (by decide +kernel) c2124tlrl_closed c2124tlrr_closed
theorem c2124tl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199034814777) c2124tll c2124tlr (by decide +kernel) c2124tll_closed c2124tlr_closed
theorem c2124trll_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trll.values = true := by
  decide +kernel
theorem c2124trlr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trlr.values = true := by
  decide +kernel
theorem c2124trl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 620725853494311) c2124trll c2124trlr (by decide +kernel) c2124trll_closed c2124trlr_closed
theorem c2124trrl_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trrl.values = true := by
  decide +kernel
theorem c2124trrr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trrr.values = true := by
  decide +kernel
theorem c2124trr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 255988640926847) c2124trrl c2124trrr (by decide +kernel) c2124trrl_closed c2124trrr_closed
theorem c2124tr_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 250199651274343) c2124trl c2124trr (by decide +kernel) c2124trl_closed c2124trr_closed
theorem c2124t_closed : every (GhostNGram.checkLocal c2124M c2124S 2) c2124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6395206454142) c2124tl c2124tr (by decide +kernel) c2124tl_closed c2124tr_closed
noncomputable def c2124 : VerifiedNonhalting4 := ⟨c2124M,
  GhostNGram.check_neverHalts c2124M c2124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2124t_closed)⟩
noncomputable def c2125M : Machine 4 := unpackMachine4 6187847577
noncomputable def c2125tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4cfc00c00f0c3c3cfc
noncomputable def c2125tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2125tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2125tll c2125tlr
noncomputable def c2125trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2125trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2125tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2125trl c2125trr
noncomputable def c2125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2125tl c2125tr
noncomputable def c2125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2125t⟩
theorem c2125tll_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tll.values = true := by
  decide +kernel
theorem c2125tlr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tlr.values = true := by
  decide +kernel
theorem c2125tl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2125tll c2125tlr (by decide +kernel) c2125tll_closed c2125tlr_closed
theorem c2125trl_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125trl.values = true := by
  decide +kernel
theorem c2125trr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125trr.values = true := by
  decide +kernel
theorem c2125tr_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2125trl c2125trr (by decide +kernel) c2125trl_closed c2125trr_closed
theorem c2125t_closed : every (GhostNGram.checkLocal c2125M c2125S 1) c2125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2125tl c2125tr (by decide +kernel) c2125tl_closed c2125tr_closed
noncomputable def c2125 : VerifiedNonhalting4 := ⟨c2125M,
  GhostNGram.check_neverHalts c2125M c2125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2125t_closed)⟩
noncomputable def c2126M : Machine 4 := unpackMachine4 6187847597
noncomputable def c2126tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4cfc00c00f0c3c3cfc
noncomputable def c2126tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2126tll c2126tlr
noncomputable def c2126trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2126trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2126trl c2126trr
noncomputable def c2126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2126tl c2126tr
noncomputable def c2126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2126t⟩
theorem c2126tll_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tll.values = true := by
  decide +kernel
theorem c2126tlr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tlr.values = true := by
  decide +kernel
theorem c2126tl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2126tll c2126tlr (by decide +kernel) c2126tll_closed c2126tlr_closed
theorem c2126trl_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trl.values = true := by
  decide +kernel
theorem c2126trr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126trr.values = true := by
  decide +kernel
theorem c2126tr_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2126trl c2126trr (by decide +kernel) c2126trl_closed c2126trr_closed
theorem c2126t_closed : every (GhostNGram.checkLocal c2126M c2126S 1) c2126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2126tl c2126tr (by decide +kernel) c2126tl_closed c2126tr_closed
noncomputable def c2126 : VerifiedNonhalting4 := ⟨c2126M,
  GhostNGram.check_neverHalts c2126M c2126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2126t_closed)⟩
noncomputable def c2127M : Machine 4 := unpackMachine4 6191047217
noncomputable def c2127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc83fecfcbff10fc8ff2cfc70f10fc70f000c00f003c4ff1
noncomputable def c2127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0333ffbffe003f0cf
noncomputable def c2127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2127tl c2127tr
noncomputable def c2127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2127t⟩
theorem c2127tl_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tl.values = true := by
  decide +kernel
theorem c2127tr_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127tr.values = true := by
  decide +kernel
theorem c2127t_closed : every (GhostNGram.checkLocal c2127M c2127S 1) c2127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2127tl c2127tr (by decide +kernel) c2127tl_closed c2127tr_closed
noncomputable def c2127 : VerifiedNonhalting4 := ⟨c2127M,
  GhostNGram.check_neverHalts c2127M c2127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2127t_closed)⟩
noncomputable def c2128M : Machine 4 := unpackMachine4 6197447217
noncomputable def c2128tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x541804d6ea400000032810001778ca040760135ba93b140026b220c50009ac80000000060000056ef18001d80026aa32c50009ac8
noncomputable def c2128tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x54329adf2c8003a6b7cb262a09adf2c807ca6b7cb200000194e080003c65382865804d6ea73960135ba9000e04d6ec400026b779e
noncomputable def c2128tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071058738089) c2128tll c2128tlr
noncomputable def c2128trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb14000249c0038003617000f778d85e0c5000092762a4000120c076000050f86729adf2cb39ca6b7cb23b14000120c07656ef50f
noncomputable def c2128trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce7204d597d50c813565f3e7204d597e19c813565fce58002555d8a8013565f5418002555cf9600095578658002555c07c813565f
noncomputable def c2128tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014995056703) c2128trl c2128trr
noncomputable def c2128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072842898610) c2128tl c2128tr
noncomputable def c2128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9adc09ad6ef0013778c0018000), (unpackWindows 16 3 5 0xce730ce4f9caa1901f2c543396432c3e58a830076658a831476280038000), c2128t⟩
theorem c2128tll_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tll.values = true := by
  decide +kernel
theorem c2128tlr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tlr.values = true := by
  decide +kernel
theorem c2128tl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071058738089) c2128tll c2128tlr (by decide +kernel) c2128tll_closed c2128tlr_closed
theorem c2128trl_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trl.values = true := by
  decide +kernel
theorem c2128trr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128trr.values = true := by
  decide +kernel
theorem c2128tr_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014995056703) c2128trl c2128trr (by decide +kernel) c2128trl_closed c2128trr_closed
theorem c2128t_closed : every (GhostNGram.checkLocal c2128M c2128S 2) c2128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072842898610) c2128tl c2128tr (by decide +kernel) c2128tl_closed c2128tr_closed
noncomputable def c2128 : VerifiedNonhalting4 := ⟨c2128M,
  GhostNGram.check_neverHalts c2128M c2128S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2128t_closed)⟩
noncomputable def c2129M : Machine 4 := unpackMachine4 6200647217
noncomputable def c2129tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x86729adf2c8ec826b7cb264329adf2c80005de5382000e04d6ec4000006538200009adde7a1960135ba900015bbca059060135ba9cb140026b20000000018001d80026aa20c50009ac80000000ca073960135ba9
noncomputable def c2129tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x339c813565f643204d597e19c813565fce58002555d90600095578658002555cec8013565fcb14000249c003d6ef6178314000249c076000050f3b14000120d8a90000483000e000d85c07626b783f
noncomputable def c2129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546744061106) c2129tl c2129tr
noncomputable def c2129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x135b8135adde00240018000), (unpackWindows 12 3 5 0xce730ce590c9d90ce590cb190600eccb1506280038000), c2129t⟩
theorem c2129tl_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tl.values = true := by
  decide +kernel
theorem c2129tr_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129tr.values = true := by
  decide +kernel
theorem c2129t_closed : every (GhostNGram.checkLocal c2129M c2129S 2) c2129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546744061106) c2129tl c2129tr (by decide +kernel) c2129tl_closed c2129tr_closed
noncomputable def c2129 : VerifiedNonhalting4 := ⟨c2129M,
  GhostNGram.check_neverHalts c2129M c2129S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2129t_closed)⟩
noncomputable def c2130M : Machine 4 := unpackMachine4 6203847217
noncomputable def c2130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc83fecfcbff10fc8ff2cfc70f10fc70f000c00f003c4ff1
noncomputable def c2130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0333ffbffe003f0cf
noncomputable def c2130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2130tl c2130tr
noncomputable def c2130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2130t⟩
theorem c2130tl_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tl.values = true := by
  decide +kernel
theorem c2130tr_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130tr.values = true := by
  decide +kernel
theorem c2130t_closed : every (GhostNGram.checkLocal c2130M c2130S 1) c2130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2130tl c2130tr (by decide +kernel) c2130tl_closed c2130tr_closed
noncomputable def c2130 : VerifiedNonhalting4 := ⟨c2130M,
  GhostNGram.check_neverHalts c2130M c2130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2130t_closed)⟩
noncomputable def c2131M : Machine 4 := unpackMachine4 6207047217
noncomputable def c2131tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25060135ba93e5804d6ea400000032810000f48ca040760135ba93b140026b220c50009ac8000000006000005de918001d80026aa32c50009ac8
noncomputable def c2131tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e729adf2c952826b7cb201f29adf2ca50ca6b7cb200009194e0800026b779ece5804d6ea40038135bb100000194e08003a6b7cb2
noncomputable def c2131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2308009319337) c2131tll c2131tlr
noncomputable def c2131trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32c500009273b155bbe49c0038003617000ef48d85e0c5000092700015bbd20c076000050fce729adf2c8ec5000048362a4000120c0765de950f
noncomputable def c2131trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xce7204d597e50c813565f3e7204d597e19c813565fce58002555d528013565f9418002555cf9600095578658002555c07c813565f
noncomputable def c2131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694673631295) c2131trl c2131trr
noncomputable def c2131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2309793479858) c2131tl c2131tr
noncomputable def c2131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4d6e04d6b77dde90012f48c0018000), (unpackWindows 17 3 5 0x673986727ce650c80f962a4a943396432c3e592830076658a831476280038000), c2131t⟩
theorem c2131tll_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tll.values = true := by
  decide +kernel
theorem c2131tlr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tlr.values = true := by
  decide +kernel
theorem c2131tl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2308009319337) c2131tll c2131tlr (by decide +kernel) c2131tll_closed c2131tlr_closed
theorem c2131trl_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trl.values = true := by
  decide +kernel
theorem c2131trr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131trr.values = true := by
  decide +kernel
theorem c2131tr_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694673631295) c2131trl c2131trr (by decide +kernel) c2131trl_closed c2131trr_closed
theorem c2131t_closed : every (GhostNGram.checkLocal c2131M c2131S 2) c2131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2309793479858) c2131tl c2131tr (by decide +kernel) c2131tl_closed c2131tr_closed
noncomputable def c2131 : VerifiedNonhalting4 := ⟨c2131M,
  GhostNGram.check_neverHalts c2131M c2131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2131t_closed)⟩
noncomputable def c2132M : Machine 4 := unpackMachine4 6210247217
noncomputable def c2132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff200cf00f0fcb3f200c00f1c3c4ff2
noncomputable def c2132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2132t⟩
theorem c2132t_closed : every (GhostNGram.checkLocal c2132M c2132S 1) c2132t.values = true := by
  decide +kernel
noncomputable def c2132 : VerifiedNonhalting4 := ⟨c2132M,
  GhostNGram.check_neverHalts c2132M c2132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2132t_closed)⟩
noncomputable def c2133M : Machine 4 := unpackMachine4 7759047277
noncomputable def c2133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330c3c3300ccfc000c0c300f0c3c033000c3030ccc03f0
noncomputable def c2133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc80f2cfc4ff100cb0f133c73ccc3303cc03c43f1
noncomputable def c2133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2133tll c2133tlr
noncomputable def c2133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03030cc03cf380030c0c30e0338ff20fcb3f200383ce
noncomputable def c2133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3c30f3c3c00f0f0cfc3303c0cf
noncomputable def c2133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2133trl c2133trr
noncomputable def c2133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2133tl c2133tr
noncomputable def c2133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2133t⟩
theorem c2133tll_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tll.values = true := by
  decide +kernel
theorem c2133tlr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tlr.values = true := by
  decide +kernel
theorem c2133tl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2133tll c2133tlr (by decide +kernel) c2133tll_closed c2133tlr_closed
theorem c2133trl_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trl.values = true := by
  decide +kernel
theorem c2133trr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133trr.values = true := by
  decide +kernel
theorem c2133tr_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2133trl c2133trr (by decide +kernel) c2133trl_closed c2133trr_closed
theorem c2133t_closed : every (GhostNGram.checkLocal c2133M c2133S 1) c2133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2133tl c2133tr (by decide +kernel) c2133tl_closed c2133tr_closed
noncomputable def c2133 : VerifiedNonhalting4 := ⟨c2133M,
  GhostNGram.check_neverHalts c2133M c2133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2133t_closed)⟩
noncomputable def c2134M : Machine 4 := unpackMachine4 7765447277
noncomputable def c2134tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f033fc0cf30303c0ccf030cc00f30000c0c030330c30f30
noncomputable def c2134tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33030c30c30330cc3030cc0cc0030c00c03030030c
noncomputable def c2134tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c2134tlll c2134tllr
noncomputable def c2134tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf1333c700f10c3c40cf130f30cfcc33c30c0cc3333000f1
noncomputable def c2134tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc80332c0cc80f32c00c80c320cfc43ff1000cb0c32
noncomputable def c2134tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2134tlrl c2134tlrr
noncomputable def c2134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c2134tll c2134tlr
noncomputable def c2134trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff2c3fcb03f230fc833f2c33c8ccf2c03c8c0f2033c803f2
noncomputable def c2134trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f03ce03f3b0fcec033b0ccec303b030ec3c3803ce
noncomputable def c2134trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196622) c2134trll c2134trlr
noncomputable def c2134trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c0f0cc3c300fcc03c3c0f0f30c33c30cc0c3f030c30c3fc3
noncomputable def c2134trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f3ccf3f33c33cfcc33cf0cf0fc3f3f0f0c33c3ccf
noncomputable def c2134trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209679) c2134trrl c2134trrr
noncomputable def c2134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15363) c2134trl c2134trr
noncomputable def c2134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2134tl c2134tr
noncomputable def c2134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xccc00), c2134t⟩
theorem c2134tlll_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tlll.values = true := by
  decide +kernel
theorem c2134tllr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tllr.values = true := by
  decide +kernel
theorem c2134tll_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c2134tlll c2134tllr (by decide +kernel) c2134tlll_closed c2134tllr_closed
theorem c2134tlrl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tlrl.values = true := by
  decide +kernel
theorem c2134tlrr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tlrr.values = true := by
  decide +kernel
theorem c2134tlr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2134tlrl c2134tlrr (by decide +kernel) c2134tlrl_closed c2134tlrr_closed
theorem c2134tl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c2134tll c2134tlr (by decide +kernel) c2134tll_closed c2134tlr_closed
theorem c2134trll_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trll.values = true := by
  decide +kernel
theorem c2134trlr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trlr.values = true := by
  decide +kernel
theorem c2134trl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196622) c2134trll c2134trlr (by decide +kernel) c2134trll_closed c2134trlr_closed
theorem c2134trrl_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trrl.values = true := by
  decide +kernel
theorem c2134trrr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trrr.values = true := by
  decide +kernel
theorem c2134trr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209679) c2134trrl c2134trrr (by decide +kernel) c2134trrl_closed c2134trrr_closed
theorem c2134tr_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15363) c2134trl c2134trr (by decide +kernel) c2134trl_closed c2134trr_closed
theorem c2134t_closed : every (GhostNGram.checkLocal c2134M c2134S 2) c2134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2134tl c2134tr (by decide +kernel) c2134tl_closed c2134tr_closed
noncomputable def c2134 : VerifiedNonhalting4 := ⟨c2134M,
  GhostNGram.check_neverHalts c2134M c2134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2134t_closed)⟩
noncomputable def c2135M : Machine 4 := unpackMachine4 7768647277
noncomputable def c2135tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c330cc303030ccc333f0003333000c3030c3c300c
noncomputable def c2135tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c833233c4ff100c8f3103c433100c7031ccc70f1
noncomputable def c2135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c2135tll c2135tlr
noncomputable def c2135trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3b3ce0c380cec33b3f23fc8cf203cb0f20fc800e
noncomputable def c2135trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf303fc0f3c0ccc33f0cf0f
noncomputable def c2135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c2135trl c2135trr
noncomputable def c2135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2135tl c2135tr
noncomputable def c2135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2135t⟩
theorem c2135tll_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tll.values = true := by
  decide +kernel
theorem c2135tlr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tlr.values = true := by
  decide +kernel
theorem c2135tl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c2135tll c2135tlr (by decide +kernel) c2135tll_closed c2135tlr_closed
theorem c2135trl_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135trl.values = true := by
  decide +kernel
theorem c2135trr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135trr.values = true := by
  decide +kernel
theorem c2135tr_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c2135trl c2135trr (by decide +kernel) c2135trl_closed c2135trr_closed
theorem c2135t_closed : every (GhostNGram.checkLocal c2135M c2135S 1) c2135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2135tl c2135tr (by decide +kernel) c2135tl_closed c2135tr_closed
noncomputable def c2135 : VerifiedNonhalting4 := ⟨c2135M,
  GhostNGram.check_neverHalts c2135M c2135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2135t_closed)⟩
noncomputable def c2136M : Machine 4 := unpackMachine4 7775047277
noncomputable def c2136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f10c300f133c43f000c303003c000c
noncomputable def c2136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333cc0303c83f20f38303
noncomputable def c2136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2136tl c2136tr
noncomputable def c2136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2136t⟩
theorem c2136tl_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tl.values = true := by
  decide +kernel
theorem c2136tr_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136tr.values = true := by
  decide +kernel
theorem c2136t_closed : every (GhostNGram.checkLocal c2136M c2136S 1) c2136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2136tl c2136tr (by decide +kernel) c2136tl_closed c2136tr_closed
noncomputable def c2136 : VerifiedNonhalting4 := ⟨c2136M,
  GhostNGram.check_neverHalts c2136M c2136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2136t_closed)⟩
noncomputable def c2137M : Machine 4 := unpackMachine4 7797447277
noncomputable def c2137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333c3fe03c83f2300c3f103c4cf10030030c0c03f00c30032
noncomputable def c2137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2137t⟩
theorem c2137t_closed : every (GhostNGram.checkLocal c2137M c2137S 1) c2137t.values = true := by
  decide +kernel
noncomputable def c2137 : VerifiedNonhalting4 := ⟨c2137M,
  GhostNGram.check_neverHalts c2137M c2137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2137t_closed)⟩
noncomputable def c2138M : Machine 4 := unpackMachine4 7800647277
noncomputable def c2138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0ff80f20fc8c030fc40f133c400c00c30300c30032
noncomputable def c2138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2138t⟩
theorem c2138t_closed : every (GhostNGram.checkLocal c2138M c2138S 1) c2138t.values = true := by
  decide +kernel
noncomputable def c2138 : VerifiedNonhalting4 := ⟨c2138M,
  GhostNGram.check_neverHalts c2138M c2138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2138t_closed)⟩
noncomputable def c2139M : Machine 4 := unpackMachine4 7807047277
noncomputable def c2139tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f133c40320c300cc00c303000303cc
noncomputable def c2139tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f0cc0f333cc0300f80fe0ff80c3
noncomputable def c2139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2139tl c2139tr
noncomputable def c2139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2139t⟩
theorem c2139tl_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tl.values = true := by
  decide +kernel
theorem c2139tr_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139tr.values = true := by
  decide +kernel
theorem c2139t_closed : every (GhostNGram.checkLocal c2139M c2139S 1) c2139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2139tl c2139tr (by decide +kernel) c2139tl_closed c2139tr_closed
noncomputable def c2139 : VerifiedNonhalting4 := ⟨c2139M,
  GhostNGram.check_neverHalts c2139M c2139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2139t_closed)⟩
noncomputable def c2140M : Machine 4 := unpackMachine4 7810247277
noncomputable def c2140tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f100c8f0cc0c40f1303030c00c000cc03330c
noncomputable def c2140tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03303fc0f0fcb3f203cb0f233c8ff2
noncomputable def c2140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2140tl c2140tr
noncomputable def c2140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2140t⟩
theorem c2140tl_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tl.values = true := by
  decide +kernel
theorem c2140tr_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140tr.values = true := by
  decide +kernel
theorem c2140t_closed : every (GhostNGram.checkLocal c2140M c2140S 1) c2140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2140tl c2140tr (by decide +kernel) c2140tl_closed c2140tr_closed
noncomputable def c2140 : VerifiedNonhalting4 := ⟨c2140M,
  GhostNGram.check_neverHalts c2140M c2140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2140t_closed)⟩
noncomputable def c2141M : Machine 4 := unpackMachine4 7874247277
noncomputable def c2141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c300f1c3c430c00c000cc03330c
noncomputable def c2141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333f3f203cb0f20fc8ff2
noncomputable def c2141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2141tl c2141tr
noncomputable def c2141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2141t⟩
theorem c2141tl_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tl.values = true := by
  decide +kernel
theorem c2141tr_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141tr.values = true := by
  decide +kernel
theorem c2141t_closed : every (GhostNGram.checkLocal c2141M c2141S 1) c2141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2141tl c2141tr (by decide +kernel) c2141tl_closed c2141tr_closed
noncomputable def c2141 : VerifiedNonhalting4 := ⟨c2141M,
  GhostNGram.check_neverHalts c2141M c2141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2141t_closed)⟩
noncomputable def c2142M : Machine 4 := unpackMachine4 7938247277
noncomputable def c2142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c80f1c3c40320c3330c00c000cc030f0c
noncomputable def c2142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333c0030fcb3f23fcb003
noncomputable def c2142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2142tl c2142tr
noncomputable def c2142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2142t⟩
theorem c2142tl_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tl.values = true := by
  decide +kernel
theorem c2142tr_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142tr.values = true := by
  decide +kernel
theorem c2142t_closed : every (GhostNGram.checkLocal c2142M c2142S 1) c2142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2142tl c2142tr (by decide +kernel) c2142tl_closed c2142tr_closed
noncomputable def c2142 : VerifiedNonhalting4 := ⟨c2142M,
  GhostNGram.check_neverHalts c2142M c2142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2142t_closed)⟩
noncomputable def c2143M : Machine 4 := unpackMachine4 8130335277
noncomputable def c2143tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703d3c300f1c3c4c0c0c3000c00c0c30c03330c
noncomputable def c2143tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fc8c03303f0f20fcb032c3f403203cb3f2
noncomputable def c2143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2143tl c2143tr
noncomputable def c2143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2143t⟩
theorem c2143tl_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tl.values = true := by
  decide +kernel
theorem c2143tr_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143tr.values = true := by
  decide +kernel
theorem c2143t_closed : every (GhostNGram.checkLocal c2143M c2143S 1) c2143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2143tl c2143tr (by decide +kernel) c2143tl_closed c2143tr_closed
noncomputable def c2143 : VerifiedNonhalting4 := ⟨c2143M,
  GhostNGram.check_neverHalts c2143M c2143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2143t_closed)⟩
noncomputable def c2144M : Machine 4 := unpackMachine4 8386255277
noncomputable def c2144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334f0c03c70f1c03030c00c3c30003330c
noncomputable def c2144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333f3f203cb0f20fc8ff2
noncomputable def c2144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2144tl c2144tr
noncomputable def c2144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2144t⟩
theorem c2144tl_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tl.values = true := by
  decide +kernel
theorem c2144tr_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144tr.values = true := by
  decide +kernel
theorem c2144t_closed : every (GhostNGram.checkLocal c2144M c2144S 1) c2144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2144tl c2144tr (by decide +kernel) c2144tl_closed c2144tr_closed
noncomputable def c2144 : VerifiedNonhalting4 := ⟨c2144M,
  GhostNGram.check_neverHalts c2144M c2144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2144t_closed)⟩
noncomputable def c2145M : Machine 4 := unpackMachine4 8386263277
noncomputable def c2145tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f1c034f0c00c40f1c03030c00c3c30003330c
noncomputable def c2145tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf0fcb3f200c80f2c3c8ff2
noncomputable def c2145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2145tl c2145tr
noncomputable def c2145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2145t⟩
theorem c2145tl_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tl.values = true := by
  decide +kernel
theorem c2145tr_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145tr.values = true := by
  decide +kernel
theorem c2145t_closed : every (GhostNGram.checkLocal c2145M c2145S 1) c2145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2145tl c2145tr (by decide +kernel) c2145tl_closed c2145tr_closed
noncomputable def c2145 : VerifiedNonhalting4 := ⟨c2145M,
  GhostNGram.check_neverHalts c2145M c2145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2145t_closed)⟩
noncomputable def c2146M : Machine 4 := unpackMachine4 8386279277
noncomputable def c2146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303cc3303c83f2003cccd03c40cd003003030c3c300c30032
noncomputable def c2146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2146t⟩
theorem c2146t_closed : every (GhostNGram.checkLocal c2146M c2146S 1) c2146t.values = true := by
  decide +kernel
noncomputable def c2146 : VerifiedNonhalting4 := ⟨c2146M,
  GhostNGram.check_neverHalts c2146M c2146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2146t_closed)⟩
noncomputable def c2147M : Machine 4 := unpackMachine4 8386295277
noncomputable def c2147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf03c83f230cc0f1333400c00c3c300c30032
noncomputable def c2147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2147t⟩
theorem c2147t_closed : every (GhostNGram.checkLocal c2147M c2147S 1) c2147t.values = true := by
  decide +kernel
noncomputable def c2147 : VerifiedNonhalting4 := ⟨c2147M,
  GhostNGram.check_neverHalts c2147M c2147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2147t_closed)⟩
noncomputable def c2148M : Machine 4 := unpackMachine4 8386303277
noncomputable def c2148tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb000ab740000000ca06dda80739e8b76a39ce7a2ddace739e80001ac42c700006b10b3c00000000602dd48000180000001c2c72dda80039e8
noncomputable def c2148tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4f586d9002d3d61b66d6ece73d5500003d61b6400b0f586d905ba39cf556d6e8e73d55b5ba000f49416e8073d55b5ba01cf55416ece73d55
noncomputable def c2148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98381610277) c2148tll c2148tlr
noncomputable def c2148trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb0f58ec2002d3d63b080006b0d38205ac0003aa800b0003ec2002d39eb1d416b4e7ac7505ac01eb1d400b0e7ac7505ac39eb1d40000065382
noncomputable def c2148trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bb39eab8c007cf5883705ba01eab8c16e8e7aae3000e3d620dc0078f58837b5ba000120c16e800050f000e000e05c003cf58837
noncomputable def c2148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112252890) c2148trl c2148trr
noncomputable def c2148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953292917) c2148tl c2148tr
noncomputable def c2148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x273d0e7a00f53d607ac4e731ce601cc0018000), (unpackWindows 5 3 5 0x5add05ba0b5800b0000), c2148t⟩
theorem c2148tll_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tll.values = true := by
  decide +kernel
theorem c2148tlr_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tlr.values = true := by
  decide +kernel
theorem c2148tl_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98381610277) c2148tll c2148tlr (by decide +kernel) c2148tll_closed c2148tlr_closed
theorem c2148trl_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148trl.values = true := by
  decide +kernel
theorem c2148trr_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148trr.values = true := by
  decide +kernel
theorem c2148tr_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112252890) c2148trl c2148trr (by decide +kernel) c2148trl_closed c2148trr_closed
theorem c2148t_closed : every (GhostNGram.checkLocal c2148M c2148S 2) c2148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953292917) c2148tl c2148tr (by decide +kernel) c2148tl_closed c2148tr_closed
noncomputable def c2148 : VerifiedNonhalting4 := ⟨c2148M,
  GhostNGram.check_neverHalts c2148M c2148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2148t_closed)⟩
noncomputable def c2149M : Machine 4 := unpackMachine4 8386319277
noncomputable def c2149tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29be8e739e000293c59b429be80039e0a6fa01ce78000059b0a1c000000006029b48000180000001c287000a0f166d0
noncomputable def c2149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa53739cf1d694d8073c75a53639cf1d694d8003c250028002a9b000a62caa6c0000000ca0400062cd7d1
noncomputable def c2149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2868717763040) c2149tll c2149tlr
noncomputable def c2149trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800381700298b3770a94d80004830536000143c14a4f16daa000166bce0814a0000daa05283c5b6a800a0003dc2
noncomputable def c2149trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x52939e2dbc14a0078b6f052839e2dbe94d8e78edb05373c594dc003e2cd83fa53601e3b6e94dce78edb
noncomputable def c2149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89539044663) c2149trl c2149trr
noncomputable def c2149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c2149tl c2149tr
noncomputable def c2149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139e073c00789e2c3c5a7398e7300e78b340018000), (unpackWindows 4 3 5 0xa5360a5000a0000), c2149t⟩
theorem c2149tll_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tll.values = true := by
  decide +kernel
theorem c2149tlr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tlr.values = true := by
  decide +kernel
theorem c2149tl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2868717763040) c2149tll c2149tlr (by decide +kernel) c2149tll_closed c2149tlr_closed
theorem c2149trl_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149trl.values = true := by
  decide +kernel
theorem c2149trr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149trr.values = true := by
  decide +kernel
theorem c2149tr_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89539044663) c2149trl c2149trr (by decide +kernel) c2149trl_closed c2149trr_closed
theorem c2149t_closed : every (GhostNGram.checkLocal c2149M c2149S 2) c2149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c2149tl c2149tr (by decide +kernel) c2149tl_closed c2149tr_closed
noncomputable def c2149 : VerifiedNonhalting4 := ⟨c2149M,
  GhostNGram.check_neverHalts c2149M c2149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2149t_closed)⟩
noncomputable def c2150M : Machine 4 := unpackMachine4 8386335277
noncomputable def c2150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cfd3c33f0c03c7c0c0c3000c00c3c30c03330c
noncomputable def c2150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfffc8c33303c3f2cfc80f200cb032c3c8ff2
noncomputable def c2150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2150tl c2150tr
noncomputable def c2150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2150t⟩
theorem c2150tl_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tl.values = true := by
  decide +kernel
theorem c2150tr_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150tr.values = true := by
  decide +kernel
theorem c2150t_closed : every (GhostNGram.checkLocal c2150M c2150S 1) c2150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2150tl c2150tr (by decide +kernel) c2150tl_closed c2150tr_closed
noncomputable def c2150 : VerifiedNonhalting4 := ⟨c2150M,
  GhostNGram.check_neverHalts c2150M c2150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2150t_closed)⟩
noncomputable def c2151M : Machine 4 := unpackMachine4 8386359277
noncomputable def c2151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f730c3c300f1c030c0c00c3c30003030c
noncomputable def c2151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0f0fcb3f2c0c80f2c3c8ff2
noncomputable def c2151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2151tl c2151tr
noncomputable def c2151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2151t⟩
theorem c2151tl_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tl.values = true := by
  decide +kernel
theorem c2151tr_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151tr.values = true := by
  decide +kernel
theorem c2151t_closed : every (GhostNGram.checkLocal c2151M c2151S 1) c2151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2151tl c2151tr (by decide +kernel) c2151tl_closed c2151tr_closed
noncomputable def c2151 : VerifiedNonhalting4 := ⟨c2151M,
  GhostNGram.check_neverHalts c2151M c2151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2151t_closed)⟩
noncomputable def c2152M : Machine 4 := unpackMachine4 8386383277
noncomputable def c2152t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0fc803203c8c3333f40f10fc400c00c3c300c303fd
noncomputable def c2152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2152t⟩
theorem c2152t_closed : every (GhostNGram.checkLocal c2152M c2152S 1) c2152t.values = true := by
  decide +kernel
noncomputable def c2152 : VerifiedNonhalting4 := ⟨c2152M,
  GhostNGram.check_neverHalts c2152M c2152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2152t_closed)⟩
noncomputable def c2153M : Machine 4 := unpackMachine4 8453447277
noncomputable def c2153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc3103c70f10c3330c00c000cc030f0c
noncomputable def c2153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333cff2c3c83f2cfc8cce
noncomputable def c2153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2153tl c2153tr
noncomputable def c2153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2153t⟩
theorem c2153tl_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tl.values = true := by
  decide +kernel
theorem c2153tr_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153tr.values = true := by
  decide +kernel
theorem c2153t_closed : every (GhostNGram.checkLocal c2153M c2153S 1) c2153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2153tl c2153tr (by decide +kernel) c2153tl_closed c2153tr_closed
noncomputable def c2153 : VerifiedNonhalting4 := ⟨c2153M,
  GhostNGram.check_neverHalts c2153M c2153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2153t_closed)⟩
noncomputable def c2154M : Machine 4 := unpackMachine4 8459847277
noncomputable def c2154tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbc3103c70f10c3330c00c000cc030f0c
noncomputable def c2154tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf3fcb00ec3c83f2cfc8cce
noncomputable def c2154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2154tl c2154tr
noncomputable def c2154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2154t⟩
theorem c2154tl_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tl.values = true := by
  decide +kernel
theorem c2154tr_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154tr.values = true := by
  decide +kernel
theorem c2154t_closed : every (GhostNGram.checkLocal c2154M c2154S 1) c2154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2154tl c2154tr (by decide +kernel) c2154tl_closed c2154tr_closed
noncomputable def c2154 : VerifiedNonhalting4 := ⟨c2154M,
  GhostNGram.check_neverHalts c2154M c2154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2154t_closed)⟩
noncomputable def c2155M : Machine 4 := unpackMachine4 8469447277
noncomputable def c2155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0fc8cce30cc0f100c830c00c000cf0c40f2
noncomputable def c2155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2155t⟩
theorem c2155t_closed : every (GhostNGram.checkLocal c2155M c2155S 1) c2155t.values = true := by
  decide +kernel
noncomputable def c2155 : VerifiedNonhalting4 := ⟨c2155M,
  GhostNGram.check_neverHalts c2155M c2155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2155t_closed)⟩
noncomputable def c2156M : Machine 4 := unpackMachine4 8475847277
noncomputable def c2156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc32003c8f3f13ffc400323c0c400f1000c0000c00c30f0f1
noncomputable def c2156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c33330fccc300f0cf383fce00c380f0e0c3383033
noncomputable def c2156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2156tl c2156tr
noncomputable def c2156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c2156t⟩
theorem c2156tl_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tl.values = true := by
  decide +kernel
theorem c2156tr_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156tr.values = true := by
  decide +kernel
theorem c2156t_closed : every (GhostNGram.checkLocal c2156M c2156S 2) c2156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2156tl c2156tr (by decide +kernel) c2156tl_closed c2156tr_closed
noncomputable def c2156 : VerifiedNonhalting4 := ⟨c2156M,
  GhostNGram.check_neverHalts c2156M c2156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2156t_closed)⟩
noncomputable def c2157M : Machine 4 := unpackMachine4 8479047277
noncomputable def c2157tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32810024002a5b0009628a96c96d20000a0400917146c800000000600000007091c000146c24700095f146c8
noncomputable def c2157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a400036a800051af38294b6001709a5bedef7be196fa0016f865be80b7be196fa5bdef840000065382
noncomputable def c2157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103339977) c2157tll c2157tlr
noncomputable def c2157trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3800381794b77bdf1da52d800048304b6000143e52d80b7c7604a57c536a80090003dc200258a3770a52d96f7c76
noncomputable def c2157trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4a57be29bc12900b8a6f04a45be29be52d96f8ed304b77c514dc003e28d83f94b602e3b4e52ddef8ed3
noncomputable def c2157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80957490487) c2157trl c2157trr
noncomputable def c2157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79749533098) c2157tl c2157tr
noncomputable def c2157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbdf05be005c5ef72dee02def8a1714c51a00140018000), (unpackWindows 4 3 5 0x94b609480090000), c2157t⟩
theorem c2157tll_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tll.values = true := by
  decide +kernel
theorem c2157tlr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tlr.values = true := by
  decide +kernel
theorem c2157tl_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103339977) c2157tll c2157tlr (by decide +kernel) c2157tll_closed c2157tlr_closed
theorem c2157trl_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157trl.values = true := by
  decide +kernel
theorem c2157trr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157trr.values = true := by
  decide +kernel
theorem c2157tr_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80957490487) c2157trl c2157trr (by decide +kernel) c2157trl_closed c2157trr_closed
theorem c2157t_closed : every (GhostNGram.checkLocal c2157M c2157S 2) c2157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79749533098) c2157tl c2157tr (by decide +kernel) c2157tl_closed c2157tr_closed
noncomputable def c2157 : VerifiedNonhalting4 := ⟨c2157M,
  GhostNGram.check_neverHalts c2157M c2157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2157t_closed)⟩
noncomputable def c2158M : Machine 4 := unpackMachine4 8485447277
noncomputable def c2158tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4032fc33c3103c430ccc3300c00c000cf030f0c
noncomputable def c2158tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3f8c33303cff2ffc83f203cb0f2cfc8cfe
noncomputable def c2158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2158tl c2158tr
noncomputable def c2158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2158t⟩
theorem c2158tl_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tl.values = true := by
  decide +kernel
theorem c2158tr_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158tr.values = true := by
  decide +kernel
theorem c2158t_closed : every (GhostNGram.checkLocal c2158M c2158S 1) c2158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2158tl c2158tr (by decide +kernel) c2158tl_closed c2158tr_closed
noncomputable def c2158 : VerifiedNonhalting4 := ⟨c2158M,
  GhostNGram.check_neverHalts c2158M c2158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2158t_closed)⟩
noncomputable def c2159M : Machine 4 := unpackMachine4 8491847277
noncomputable def c2159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc33303fcfef0f8cfe30cc0f200cbc32f0c4030003030c03c43f2
noncomputable def c2159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2159t⟩
theorem c2159t_closed : every (GhostNGram.checkLocal c2159M c2159S 1) c2159t.values = true := by
  decide +kernel
noncomputable def c2159 : VerifiedNonhalting4 := ⟨c2159M,
  GhostNGram.check_neverHalts c2159M c2159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2159t_closed)⟩
noncomputable def c2160M : Machine 4 := unpackMachine4 8495047277
noncomputable def c2160tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f100c8f0cf0c40f1303030c00c000cc03330c
noncomputable def c2160tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc33303fc0fcfc8ff203cb0f20fc8cfe
noncomputable def c2160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2160tl c2160tr
noncomputable def c2160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2160t⟩
theorem c2160tl_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tl.values = true := by
  decide +kernel
theorem c2160tr_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160tr.values = true := by
  decide +kernel
theorem c2160t_closed : every (GhostNGram.checkLocal c2160M c2160S 1) c2160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2160tl c2160tr (by decide +kernel) c2160tl_closed c2160tr_closed
noncomputable def c2160 : VerifiedNonhalting4 := ⟨c2160M,
  GhostNGram.check_neverHalts c2160M c2160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2160t_closed)⟩
noncomputable def c2161M : Machine 4 := unpackMachine4 8501447277
noncomputable def c2161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f0c40f10fc430c00c03f000303cc
noncomputable def c2161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3fe0fc80fe33f8c33
noncomputable def c2161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2161tl c2161tr
noncomputable def c2161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2161t⟩
theorem c2161tl_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tl.values = true := by
  decide +kernel
theorem c2161tr_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161tr.values = true := by
  decide +kernel
theorem c2161t_closed : every (GhostNGram.checkLocal c2161M c2161S 1) c2161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2161tl c2161tr (by decide +kernel) c2161tl_closed c2161tr_closed
noncomputable def c2161 : VerifiedNonhalting4 := ⟨c2161M,
  GhostNGram.check_neverHalts c2161M c2161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2161t_closed)⟩
noncomputable def c2162M : Machine 4 := unpackMachine4 8507847277
noncomputable def c2162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cccfe0ff8c0f03c80f100c830c00c000cf0c43f2
noncomputable def c2162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2162t⟩
theorem c2162t_closed : every (GhostNGram.checkLocal c2162M c2162S 1) c2162t.values = true := by
  decide +kernel
noncomputable def c2162 : VerifiedNonhalting4 := ⟨c2162M,
  GhostNGram.check_neverHalts c2162M c2162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2162t_closed)⟩
noncomputable def c2163M : Machine 4 := unpackMachine4 8514247277
noncomputable def c2163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0fc8c33f0cc032f0c830c00c000c03c40f2
noncomputable def c2163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2163t⟩
theorem c2163t_closed : every (GhostNGram.checkLocal c2163M c2163S 1) c2163t.values = true := by
  decide +kernel
noncomputable def c2163 : VerifiedNonhalting4 := ⟨c2163M,
  GhostNGram.check_neverHalts c2163M c2163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2163t_closed)⟩
noncomputable def c2164M : Machine 4 := unpackMachine4 8712647277
noncomputable def c2164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f333c00e03c83f230cc03103c430c00c000c0330032
noncomputable def c2164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2164t⟩
theorem c2164t_closed : every (GhostNGram.checkLocal c2164M c2164S 1) c2164t.values = true := by
  decide +kernel
noncomputable def c2164 : VerifiedNonhalting4 := ⟨c2164M,
  GhostNGram.check_neverHalts c2164M c2164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2164t_closed)⟩
noncomputable def c2165M : Machine 4 := unpackMachine4 8770255277
noncomputable def c2165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f333c0f20fc8c3303c40cd00c000c0c30032
noncomputable def c2165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2165t⟩
theorem c2165t_closed : every (GhostNGram.checkLocal c2165M c2165S 1) c2165t.values = true := by
  decide +kernel
noncomputable def c2165 : VerifiedNonhalting4 := ⟨c2165M,
  GhostNGram.check_neverHalts c2165M c2165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2165t_closed)⟩
noncomputable def c2166M : Machine 4 := unpackMachine4 8770335277
noncomputable def c2166tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4f0c03c70f1303030c00c000cc03330c
noncomputable def c2166tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf0fcb3f2c0c80f2c3c8ff2
noncomputable def c2166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2166tl c2166tr
noncomputable def c2166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2166t⟩
theorem c2166tl_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tl.values = true := by
  decide +kernel
theorem c2166tr_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166tr.values = true := by
  decide +kernel
theorem c2166t_closed : every (GhostNGram.checkLocal c2166M c2166S 1) c2166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2166tl c2166tr (by decide +kernel) c2166tl_closed c2166tr_closed
noncomputable def c2166 : VerifiedNonhalting4 := ⟨c2166M,
  GhostNGram.check_neverHalts c2166M c2166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2166t_closed)⟩
noncomputable def c2167M : Machine 4 := unpackMachine4 8869447277
noncomputable def c2167tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0c8f0c03c70f1303030c00c000cc03330c
noncomputable def c2167tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33303cccf3fc80fec3c83f2cfcb0fe
noncomputable def c2167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2167tl c2167tr
noncomputable def c2167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2167t⟩
theorem c2167tl_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tl.values = true := by
  decide +kernel
theorem c2167tr_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167tr.values = true := by
  decide +kernel
theorem c2167t_closed : every (GhostNGram.checkLocal c2167M c2167S 1) c2167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2167tl c2167tr (by decide +kernel) c2167tl_closed c2167tr_closed
noncomputable def c2167 : VerifiedNonhalting4 := ⟨c2167M,
  GhostNGram.check_neverHalts c2167M c2167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2167t_closed)⟩
noncomputable def c2168M : Machine 4 := unpackMachine4 7810271297
noncomputable def c2168tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc80f2c3c703103c400d3c3030ccc3300c00c000c3030031
noncomputable def c2168tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f030f0c3f03c003c00f3f233c83f23fc8c03
noncomputable def c2168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2168tl c2168tr
noncomputable def c2168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2168t⟩
theorem c2168tl_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tl.values = true := by
  decide +kernel
theorem c2168tr_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168tr.values = true := by
  decide +kernel
theorem c2168t_closed : every (GhostNGram.checkLocal c2168M c2168S 1) c2168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2168tl c2168tr (by decide +kernel) c2168tl_closed c2168tr_closed
noncomputable def c2168 : VerifiedNonhalting4 := ⟨c2168M,
  GhostNGram.check_neverHalts c2168M c2168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2168t_closed)⟩
noncomputable def c2169M : Machine 4 := unpackMachine4 7810335297
noncomputable def c2169tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3d03f40f13c30031c3c4c0c0c3000c00c0c30c03330c
noncomputable def c2169tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf030f0c3303cff2000c3f203cb0f2cfcb003
noncomputable def c2169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2169tl c2169tr
noncomputable def c2169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2169t⟩
theorem c2169tl_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tl.values = true := by
  decide +kernel
theorem c2169tr_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169tr.values = true := by
  decide +kernel
theorem c2169t_closed : every (GhostNGram.checkLocal c2169M c2169S 1) c2169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2169tl c2169tr (by decide +kernel) c2169tl_closed c2169tr_closed
noncomputable def c2169 : VerifiedNonhalting4 := ⟨c2169M,
  GhostNGram.check_neverHalts c2169M c2169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2169t_closed)⟩
noncomputable def c2170M : Machine 4 := unpackMachine4 7810351297
noncomputable def c2170tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c803d30c80f100c7031c3c4f0c0c3330c3030030003300cf033f0c
noncomputable def c2170tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc30fc03030cc0f000cff2ffc83f233cbcf2cfcb003
noncomputable def c2170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2170tl c2170tr
noncomputable def c2170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2170t⟩
theorem c2170tl_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tl.values = true := by
  decide +kernel
theorem c2170tr_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170tr.values = true := by
  decide +kernel
theorem c2170t_closed : every (GhostNGram.checkLocal c2170M c2170S 1) c2170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2170tl c2170tr (by decide +kernel) c2170tl_closed c2170tr_closed
noncomputable def c2170 : VerifiedNonhalting4 := ⟨c2170M,
  GhostNGram.check_neverHalts c2170M c2170S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2170t_closed)⟩
noncomputable def c2171M : Machine 4 := unpackMachine4 7877447297
noncomputable def c2171t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00380c303c40300c303f2
noncomputable def c2171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2171t⟩
theorem c2171t_closed : every (GhostNGram.checkLocal c2171M c2171S 1) c2171t.values = true := by
  decide +kernel
noncomputable def c2171 : VerifiedNonhalting4 := ⟨c2171M,
  GhostNGram.check_neverHalts c2171M c2171S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2171t_closed)⟩
noncomputable def c2172M : Machine 4 := unpackMachine4 7880647297
noncomputable def c2172tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f203c70f100cb30c3c3300c00c000c0c30031
noncomputable def c2172tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c0c3c30cc0f00380030fcb3f23fc8c03
noncomputable def c2172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2172tl c2172tr
noncomputable def c2172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2172t⟩
theorem c2172tl_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tl.values = true := by
  decide +kernel
theorem c2172tr_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172tr.values = true := by
  decide +kernel
theorem c2172t_closed : every (GhostNGram.checkLocal c2172M c2172S 1) c2172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2172tl c2172tr (by decide +kernel) c2172tl_closed c2172tr_closed
noncomputable def c2172 : VerifiedNonhalting4 := ⟨c2172M,
  GhostNGram.check_neverHalts c2172M c2172S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2172t_closed)⟩
noncomputable def c2173M : Machine 4 := unpackMachine4 7887047297
noncomputable def c2173tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3c4032c0c8f0c00c030ccc300f1
noncomputable def c2173tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0c3333cc033fc800e000c0c3
noncomputable def c2173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2173tl c2173tr
noncomputable def c2173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2173t⟩
theorem c2173tl_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tl.values = true := by
  decide +kernel
theorem c2173tr_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173tr.values = true := by
  decide +kernel
theorem c2173t_closed : every (GhostNGram.checkLocal c2173M c2173S 1) c2173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2173tl c2173tr (by decide +kernel) c2173tl_closed c2173tr_closed
noncomputable def c2173 : VerifiedNonhalting4 := ⟨c2173M,
  GhostNGram.check_neverHalts c2173M c2173S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2173t_closed)⟩
noncomputable def c2174M : Machine 4 := unpackMachine4 7893447297
noncomputable def c2174t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00380c303c40300c303f2
noncomputable def c2174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2174t⟩
theorem c2174t_closed : every (GhostNGram.checkLocal c2174M c2174S 1) c2174t.values = true := by
  decide +kernel
noncomputable def c2174 : VerifiedNonhalting4 := ⟨c2174M,
  GhostNGram.check_neverHalts c2174M c2174S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2174t_closed)⟩
noncomputable def c2175M : Machine 4 := unpackMachine4 7896647297
noncomputable def c2175tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c80f2c3c703103c40323c3030ccc3300c00c000c3030031
noncomputable def c2175tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303c0c3c30fc0fc00c00e000f3f233c83f23fc8c03
noncomputable def c2175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2175tl c2175tr
noncomputable def c2175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2175t⟩
theorem c2175tl_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tl.values = true := by
  decide +kernel
theorem c2175tr_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175tr.values = true := by
  decide +kernel
theorem c2175t_closed : every (GhostNGram.checkLocal c2175M c2175S 1) c2175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2175tl c2175tr (by decide +kernel) c2175tl_closed c2175tr_closed
noncomputable def c2175 : VerifiedNonhalting4 := ⟨c2175M,
  GhostNGram.check_neverHalts c2175M c2175S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2175t_closed)⟩
noncomputable def c2176M : Machine 4 := unpackMachine4 7925447297
noncomputable def c2176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf030c0fe0ff83c30fc80f10fc43f000c00f00c3003e
noncomputable def c2176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2176t⟩
theorem c2176t_closed : every (GhostNGram.checkLocal c2176M c2176S 1) c2176t.values = true := by
  decide +kernel
noncomputable def c2176 : VerifiedNonhalting4 := ⟨c2176M,
  GhostNGram.check_neverHalts c2176M c2176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2176t_closed)⟩
noncomputable def c2177M : Machine 4 := unpackMachine4 7928647297
noncomputable def c2177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf00f80c303c40300c303f2
noncomputable def c2177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2177t⟩
theorem c2177t_closed : every (GhostNGram.checkLocal c2177M c2177S 1) c2177t.values = true := by
  decide +kernel
noncomputable def c2177 : VerifiedNonhalting4 := ⟨c2177M,
  GhostNGram.check_neverHalts c2177M c2177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2177t_closed)⟩
noncomputable def c2178M : Machine 4 := unpackMachine4 8386255297
noncomputable def c2178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334f0c03c70f1303030c00c0c30003330c
noncomputable def c2178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf03cf0f3333c0330fcb3f23fcb033
noncomputable def c2178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2178tl c2178tr
noncomputable def c2178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2178t⟩
theorem c2178tl_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tl.values = true := by
  decide +kernel
theorem c2178tr_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178tr.values = true := by
  decide +kernel
theorem c2178t_closed : every (GhostNGram.checkLocal c2178M c2178S 1) c2178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2178tl c2178tr (by decide +kernel) c2178tl_closed c2178tr_closed
noncomputable def c2178 : VerifiedNonhalting4 := ⟨c2178M,
  GhostNGram.check_neverHalts c2178M c2178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2178t_closed)⟩
noncomputable def c2179M : Machine 4 := unpackMachine4 8386263297
noncomputable def c2179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd03340f13c30031c3c4c0c0c3000c00c0c30c03330c
noncomputable def c2179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf03cf0f3303cff200cc3f203cb0f2cfcb033
noncomputable def c2179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2179tl c2179tr
noncomputable def c2179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2179t⟩
theorem c2179tl_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tl.values = true := by
  decide +kernel
theorem c2179tr_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179tr.values = true := by
  decide +kernel
theorem c2179t_closed : every (GhostNGram.checkLocal c2179M c2179S 1) c2179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2179tl c2179tr (by decide +kernel) c2179tl_closed c2179tr_closed
noncomputable def c2179 : VerifiedNonhalting4 := ⟨c2179M,
  GhostNGram.check_neverHalts c2179M c2179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2179t_closed)⟩
noncomputable def c2180M : Machine 4 := unpackMachine4 8386295297
noncomputable def c2180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330c003c7300c00c30330c0ccc33330000c3303000cc0300c
noncomputable def c2180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc0f3033ccccf300fc8c033303340ccd3333400f3
noncomputable def c2180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2180tl c2180tr
noncomputable def c2180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2180t⟩
theorem c2180tl_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tl.values = true := by
  decide +kernel
theorem c2180tr_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180tr.values = true := by
  decide +kernel
theorem c2180t_closed : every (GhostNGram.checkLocal c2180M c2180S 2) c2180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2180tl c2180tr (by decide +kernel) c2180tl_closed c2180tr_closed
noncomputable def c2180 : VerifiedNonhalting4 := ⟨c2180M,
  GhostNGram.check_neverHalts c2180M c2180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2180t_closed)⟩
noncomputable def c2181M : Machine 4 := unpackMachine4 8386311297
noncomputable def c2181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd0ccb0f1fc300f1033430ccc30c0c00c0c30f030f0c
noncomputable def c2181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccf303cf0f3f3ccff2ffc83f23ccbf32cfcb033
noncomputable def c2181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2181tl c2181tr
noncomputable def c2181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2181t⟩
theorem c2181tl_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tl.values = true := by
  decide +kernel
theorem c2181tr_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181tr.values = true := by
  decide +kernel
theorem c2181t_closed : every (GhostNGram.checkLocal c2181M c2181S 1) c2181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2181tl c2181tr (by decide +kernel) c2181tl_closed c2181tr_closed
noncomputable def c2181 : VerifiedNonhalting4 := ⟨c2181M,
  GhostNGram.check_neverHalts c2181M c2181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2181t_closed)⟩
noncomputable def c2182M : Machine 4 := unpackMachine4 8386319297
noncomputable def c2182tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30cf0c03330cccc00c30000c03030cc0c03c30
noncomputable def c2182tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03f3c033f0ccfc03cf00c3c330f03c3c33cf0
noncomputable def c2182tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c2182tlll c2182tllr
noncomputable def c2182tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330ccf030030c0cc33300ccffc0fff00c0303c0c
noncomputable def c2182tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033400f10033733cccfc3330cccf3333fcc
noncomputable def c2182tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16140) c2182tlrl c2182tlrr
noncomputable def c2182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2182tll c2182tlr
noncomputable def c2182trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcd03f34cfcd0ff3433cd3333403cd30f3733cd
noncomputable def c2182trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf333303cccc333300cccc3300ccc3333
noncomputable def c2182trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2182trll c2182trlr
noncomputable def c2182trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0f30fcccff33003c0cf3cfccc00f3303ccccf3
noncomputable def c2182trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3c3ccf30f3c30cf03c3ccf0f3033ccccf
noncomputable def c2182trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49935) c2182trrl c2182trrr
noncomputable def c2182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c2182trl c2182trr
noncomputable def c2182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2182tl c2182tr
noncomputable def c2182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2182t⟩
theorem c2182tlll_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tlll.values = true := by
  decide +kernel
theorem c2182tllr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tllr.values = true := by
  decide +kernel
theorem c2182tll_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c2182tlll c2182tllr (by decide +kernel) c2182tlll_closed c2182tllr_closed
theorem c2182tlrl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tlrl.values = true := by
  decide +kernel
theorem c2182tlrr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tlrr.values = true := by
  decide +kernel
theorem c2182tlr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16140) c2182tlrl c2182tlrr (by decide +kernel) c2182tlrl_closed c2182tlrr_closed
theorem c2182tl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2182tll c2182tlr (by decide +kernel) c2182tll_closed c2182tlr_closed
theorem c2182trll_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trll.values = true := by
  decide +kernel
theorem c2182trlr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trlr.values = true := by
  decide +kernel
theorem c2182trl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2182trll c2182trlr (by decide +kernel) c2182trll_closed c2182trlr_closed
theorem c2182trrl_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trrl.values = true := by
  decide +kernel
theorem c2182trrr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trrr.values = true := by
  decide +kernel
theorem c2182trr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49935) c2182trrl c2182trrr (by decide +kernel) c2182trrl_closed c2182trrr_closed
theorem c2182tr_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c2182trl c2182trr (by decide +kernel) c2182trl_closed c2182trr_closed
theorem c2182t_closed : every (GhostNGram.checkLocal c2182M c2182S 2) c2182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2182tl c2182tr (by decide +kernel) c2182tl_closed c2182tr_closed
noncomputable def c2182 : VerifiedNonhalting4 := ⟨c2182M,
  GhostNGram.check_neverHalts c2182M c2182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2182t_closed)⟩
noncomputable def c2183M : Machine 4 := unpackMachine4 8386335297
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3c300f1c3c430c00c0c30303330c
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0f3333f0330fcb3f23fc80f3
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 1) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 8386359297
noncomputable def c2184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f730c3c300f1c030c0c00c0c30003030c
noncomputable def c2184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0f3303cccf00cf0330fcb3f23fc80f3
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2184t⟩
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tl.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184tr.values = true := by
  decide +kernel
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 1) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 8386375297
noncomputable def c2185tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc03330cccc03c30000c03030cc0c33c30
noncomputable def c2185tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc00ff00ffc033f0cc3c33cf000fc333f0
noncomputable def c2185tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c2185tlll c2185tllr
noncomputable def c2185tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33330c03c30030ccc0303c0ccf030330c
noncomputable def c2185tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3333cc0ff333ccc0c33330cc0f33033cc
noncomputable def c2185tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c2185tlrl c2185tlrr
noncomputable def c2185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2185tll c2185tlr
noncomputable def c2185trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff4c3fd03ff40cfd03fc400fd303f4ccfd
noncomputable def c2185trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc00f3303ccc33303fc8c033330cccf33
noncomputable def c2185trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2185trll c2185trlr
noncomputable def c2185trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c33cf33f3c3ccf0c33ccccf30f3ccf0f3303cc30f33fcc03f330fcc0ff33003cc0cf
noncomputable def c2185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c2185trl c2185trr
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2185t⟩
theorem c2185tlll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlll.values = true := by
  decide +kernel
theorem c2185tllr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tllr.values = true := by
  decide +kernel
theorem c2185tll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c2185tlll c2185tllr (by decide +kernel) c2185tlll_closed c2185tllr_closed
theorem c2185tlrl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlrl.values = true := by
  decide +kernel
theorem c2185tlrr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlrr.values = true := by
  decide +kernel
theorem c2185tlr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c2185tlrl c2185tlrr (by decide +kernel) c2185tlrl_closed c2185tlrr_closed
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2185tll c2185tlr (by decide +kernel) c2185tll_closed c2185tlr_closed
theorem c2185trll_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trll.values = true := by
  decide +kernel
theorem c2185trlr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trlr.values = true := by
  decide +kernel
theorem c2185trl_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2185trll c2185trlr (by decide +kernel) c2185trll_closed c2185trlr_closed
theorem c2185trr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185trr.values = true := by
  decide +kernel
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c2185trl c2185trr (by decide +kernel) c2185trl_closed c2185trr_closed
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 2) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 8386391297
noncomputable def c2186tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3c300f1c3c430c00c0c30303330c
noncomputable def c2186tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0f3333f0330fcb3f23fc80f3
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2186t⟩
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tl.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186tr.values = true := by
  decide +kernel
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 1) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
