import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part154
noncomputable def c987M : Machine 4 := unpackMachine4 5292932777
noncomputable def c987tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fcfcff0303c0cff333fcc0fc0c3f0000c0303000fc3c3f0
noncomputable def c987tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc7cff10ffc73ff103fc70ff1c00c400f1c03c4cff1
noncomputable def c987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c987tll c987tlr
noncomputable def c987trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ffe3fff8cffef3ff83ffec03f80ffe003f700fd003fb0ffe
noncomputable def c987trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cf0c03cc0cf0000cc003c003fc0cf
noncomputable def c987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c987trl c987trr
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c987t⟩
theorem c987tll_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tll.values = true := by
  decide +kernel
theorem c987tlr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tlr.values = true := by
  decide +kernel
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c987tll c987tlr (by decide +kernel) c987tll_closed c987tlr_closed
theorem c987trl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trl.values = true := by
  decide +kernel
theorem c987trr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987trr.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c987trl c987trr (by decide +kernel) c987trl_closed c987trr_closed
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 5357764777
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303ccfe03fb0fef3fbcf1c3c4cf1f0f0030c0c0c3c03c4002
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 5359364777
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc4cfcf3f30f000c00f030f00f1
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc00f00f303cffefff83fe03fb0fecff8003
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 5548852777
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fcc0c0fec00f0c303c4c3c3cf033000c0c303cc00cd
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 5548876777
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fcc0f0030c0f0c30334f3c03c4f3000c0c3030f00fe
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 5548908777
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec00fc0303c40fd00c0c3030f0c3e
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 5548932777
noncomputable def c993tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20a80014ba87b200052ea20a852f3ba882a13bceea1ec84ef3ba87b214bceea00029af348c000b3bcd2300004ef3180000000006000001af3180000a0001230002d2f348c
noncomputable def c993tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ecccef34dc82b34bcd371ecc9af34dc7b1e0052ec20ac9af34dc82b33bcd3720a7d2f3bb07b1f4bceec1ec7cef3bb0001f3bceec20a7cef3bb0001f4bceec20a78014bb0
noncomputable def c993tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013293488) c993tlll c993tllr
noncomputable def c993tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x150502979bd64140a5e6f54f65e779bd641579de6f40f65e779bd63d979de6f400000d79bd000179de6f4000000328182b20051371ecc80144dc0001798ca055055e779bd
noncomputable def c993tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18f60297cc100000025e580f60297cc154140a5f3059050297cc153d80a5f3040f65e77cc153d979df3055055e77cc153d80a5e6f58f602979bd641579df3058f65e77cc1
noncomputable def c993tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66037840317) c993tlrl c993tlrr
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2116566332636) c993tll c993tlr
noncomputable def c993trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15050000a1b6414000286d8f602897e603d80a25f994f602897e603d80000c0d8f65e697e654140a25f980f65e697e6541579a5f999055e697e653d979a5f9990502897e6
noncomputable def c993trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x150500d784f6414035e13e0a78014627829f4bcd89dec7d2f36277b1e005189e0a7cef36277b1f3bcd89dec79af3627001e6bcd89e0a79af3627001f3bcd89c007d2f3627
noncomputable def c993trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013267495) c993trll c993trlr
noncomputable def c993trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18f6029784f5414000294c0f6029784f54140a5e13d905029784f53d80a5e13c0f65e7784f53d979de13d5055e7784f53d8035e13d8f600d784f641579de13d8f65e7784f
noncomputable def c993trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a0005157dec8001455f7b213bcd57e0a852f355f7b214bcd57e0a81af355f7b206bcd57e0a8000655f53d8000294d8f60000a537b20001957e0a84ef355f
noncomputable def c993trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719329098323) c993trrl c993trrr
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66036004943) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98998166) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x297bcee035c00a52f39de66bcc0030000), (unpackWindows 11 3 5 0xf6420a83d8f829e003d8f629ec03d8c8295050000), c993t⟩
theorem c993tlll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlll.values = true := by
  decide +kernel
theorem c993tllr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tllr.values = true := by
  decide +kernel
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013293488) c993tlll c993tllr (by decide +kernel) c993tlll_closed c993tllr_closed
theorem c993tlrl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlrl.values = true := by
  decide +kernel
theorem c993tlrr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlrr.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66037840317) c993tlrl c993tlrr (by decide +kernel) c993tlrl_closed c993tlrr_closed
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2116566332636) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trll.values = true := by
  decide +kernel
theorem c993trlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trlr.values = true := by
  decide +kernel
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013267495) c993trll c993trlr (by decide +kernel) c993trll_closed c993trlr_closed
theorem c993trrl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trrl.values = true := by
  decide +kernel
theorem c993trrr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trrr.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719329098323) c993trrl c993trrr (by decide +kernel) c993trrl_closed c993trrr_closed
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66036004943) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98998166) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 5548956777
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3c3303f0c3c00f3030f0c0fd3cf00f13cc003030c033030f00fe
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 5677764777
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fc30cc0fc00c0c203fb3033008f3c03c403c00c033030f0f02
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 5868852777
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c4c0cd0ccf3333c003c733300c0f00330000c330300ccc3303c
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f330f333cc300fcc03cccfe300ccc0fe3333400fe033f8c0f3
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 5868932777
noncomputable def c997tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ec856f3ba882a001d6ea1ec84ef3ba8000b5bcd2320a84ef3ba882a15bceea000056f3180000a0001231ec38000180000000006020a3800018000013bcc600002cef348c
noncomputable def c997tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7b333bcd3720acd6f34dc829e01d6ec1ec78075bb082b33bcd3720a7d6f3bb07b1f5bceec1ec7cef3bb0001f3bceec20a7cef3bb0001f5bceec00078075bb0
noncomputable def c997tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115271875496) c997tlll c997tllr
noncomputable def c997tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x541579de6f59055e779bd53d8000ea758f60003a9d000179de6f55050003a9d6414000ea74000000328182b201d5371ecc80754dc0001798ca040f60003a9d
noncomputable def c997tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d979df3054f65e77cc163d83ade6f55055e77cc1641579df3059050eb79bd03d83ade6f40000eb79bd53d979de6f58f65e779bd54143ade6f54f60eb79bd
noncomputable def c997tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66134178237) c997tlrl c997tlrr
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2116570526940) c997tll c997tlr
noncomputable def c997trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53d979a5f998f65e697e6541579a5f999055e697e603d979a5f998f60eb7cc100000025e580f60eb7cc154143adf3059050eb7cc153d83adf3040005e69796
noncomputable def c997trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f3bcd89e0a7cef362782a0000143dec8000050f001e000189d505000038364140000e0d4f60ea97e664143aa5f980f60ea97e663d83aa5f980f60000383
noncomputable def c997trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444466563046) c997trll c997trlr
noncomputable def c997trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x54143ade13d9050eb784f03d979de13d4f65e7784f63d979de13dec78075627541579de13dec7d6f3627001f5bcd89e0a7d6f3627829e01d589d9055e7784f
noncomputable def c997trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82a001d557dec8007555f7b213bcd57e0a856f355f7b215bcd57d4f6000385763d8000e15d505000385753d83ade13d8f60eb784f6414000e15e0a84ef355f
noncomputable def c997trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66050553935) c997trrl c997trrr
noncomputable def c997tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115219961383) c997trl c997trr
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715401620673) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3adef3b8075ade73bcc0018000), (unpackWindows 11 3 5 0xf6420a83d8f829e003d8f629ec03d8c8295050000), c997t⟩
theorem c997tlll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlll.values = true := by
  decide +kernel
theorem c997tllr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tllr.values = true := by
  decide +kernel
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115271875496) c997tlll c997tllr (by decide +kernel) c997tlll_closed c997tllr_closed
theorem c997tlrl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlrl.values = true := by
  decide +kernel
theorem c997tlrr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlrr.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66134178237) c997tlrl c997tlrr (by decide +kernel) c997tlrl_closed c997tlrr_closed
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2116570526940) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997trll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trll.values = true := by
  decide +kernel
theorem c997trlr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trlr.values = true := by
  decide +kernel
theorem c997trl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444466563046) c997trll c997trlr (by decide +kernel) c997trll_closed c997trlr_closed
theorem c997trrl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trrl.values = true := by
  decide +kernel
theorem c997trrr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trrr.values = true := by
  decide +kernel
theorem c997trr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66050553935) c997trrl c997trrr (by decide +kernel) c997trrl_closed c997trrr_closed
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115219961383) c997trl c997trr (by decide +kernel) c997trl_closed c997trr_closed
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715401620673) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 5932868777
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd30fb0f1f034ccd30c7c3100c3c3030f00f1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3303f033f0cccf3fcf80fe0cfb33e3cfb0fe
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 5932948777
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303c0330ffb3fec0cc0fec3c4cfd30c4030f0c0c3c03c70fe
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 5997764777
noncomputable def c1000tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf13ccf3f33c0ccf0c33cf0cf3333cfc0f0303c3c0f0c03c000c00330f00f0033c
noncomputable def c1000tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33efc0fb333eff30b3cc23f30b303e03308f0c2fc30830c2cc00bf002cc3083cc2
noncomputable def c1000tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1000tll c1000tlr
noncomputable def c1000trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f033f00ccf033ff3fb3cfe3f3f8c033f33f80cfe333f8f0fe0c3fb30fefc3f83cfe
noncomputable def c1000trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cf00ffc03f330fff3cfccf33f3cff0f3f03ccf0f3333cc300f
noncomputable def c1000tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1000trl c1000trr
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1000t⟩
theorem c1000tll_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tll.values = true := by
  decide +kernel
theorem c1000tlr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tlr.values = true := by
  decide +kernel
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1000tll c1000tlr (by decide +kernel) c1000tll_closed c1000tlr_closed
theorem c1000trl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000trl.values = true := by
  decide +kernel
theorem c1000trr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000trr.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1000trl c1000trr (by decide +kernel) c1000trl_closed c1000trr_closed
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 5999364777
noncomputable def c1001tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x3d9901ebb5dc63d9901ebb5dc63d9001ebbbb06419001ebbbb00000001ebb9bc001ec00007aa46419000007aa4000050000058c000000000018000000aee6718000005aee6758c03d9001ebbbb0
noncomputable def c1001tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x3d773382000000000b7968320c3d777cc103d890000038283209000003827b1ec3d777cc1831ec3d777cc1000000000328100000dcce3281001ec3d777cc17b20c3d777cc1
noncomputable def c1001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1760975278290396) c1001tll c1001tlr
noncomputable def c1001trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x7b20c0000081f8320c0000081f8320c3d76b7e6001ec0000048364190000004837b1ec3d76b7e6831ec3d76b7e68320c000f5dc20000f000f5db27b20c000f5dc2001ec3d76b7e67b20c3d76b7e6
noncomputable def c1001trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x831ec000f586f7b20c000f586f63d900000765764190000076577b1ec000f586f63d8f01ebb62f6418f01ebb62f0000f0000062f0000faee6762f03d8f01ebb62f03d9001ebb64f
noncomputable def c1001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2114155132959) c1001trl c1001trr
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3704534934) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0x1ebb000f53d773aee670000700000), (unpackWindows 13 4 5 0x6419063d9003d906418f63d8f03d8f0000f8320c7b20c831ec7b1ec001ec00000), c1001t⟩
theorem c1001tll_closed : every (GhostNGram.checkLocal c1001M c1001S 3) c1001tll.values = true := by
  decide +kernel
theorem c1001tlr_closed : every (GhostNGram.checkLocal c1001M c1001S 3) c1001tlr.values = true := by
  decide +kernel
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 3) c1001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1760975278290396) c1001tll c1001tlr (by decide +kernel) c1001tll_closed c1001tlr_closed
theorem c1001trl_closed : every (GhostNGram.checkLocal c1001M c1001S 3) c1001trl.values = true := by
  decide +kernel
theorem c1001trr_closed : every (GhostNGram.checkLocal c1001M c1001S 3) c1001trr.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 3) c1001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2114155132959) c1001trl c1001trr (by decide +kernel) c1001trl_closed c1001trr_closed
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 3) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3704534934) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 6188828777
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec0cc0f100c0cf030f03cd
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 6188852777
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fcfccc0fcccc0fec0cf0f303c4c3c3cf0cf000c03303fc03cd
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 6188876777
noncomputable def c1004tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6532001d371efc80074dca3f2001d3728f61ef1bd003d87bc6f41ef61ef1bd003f2001d371ef60007bd06514001ef400f60007bd0000b791d23000000001800001791c600002800048c001e001eec28f60007bd0
noncomputable def c1004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3de4f68f7de37cb1651f78df2c40f7de37cb1651e03df2c4007de37cb17bdf78df2c5ef780f7cb1001e03df2c40f780f7cb10001238ca05efc9ef14dca3f27bc537000000032817b2803df2a68f780f7cb1
noncomputable def c1004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67812398300) c1004tll c1004tlr
noncomputable def c1004trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7bc8e0e8aa00003837b280000e0d947de297e67bdf78a5f9a8f7de297e603d80000e0c007de297e6651e03a5f99eca00e97e67bde03a5f9800048e9796001e03a5f980f780e97e6a3de03a5f980f7de297e6
noncomputable def c1004trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1eca000755f7bd803de91deca00f78cb7bde7bc589c007de4762703de7bc589e8f79ef1627a3de001d89c0f780076277bde001d89c0f61ef2a1f7bd8000287e8f60000a1f001e000189d9478007627
noncomputable def c1004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736508967455) c1004trl c1004trr
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38806) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9ef23de3791c0038000), (unpackWindows 11 3 5 0xf651947d1ef7bde07bc007d1ec7bd807b19450000), c1004t⟩
theorem c1004tll_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tll.values = true := by
  decide +kernel
theorem c1004tlr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tlr.values = true := by
  decide +kernel
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67812398300) c1004tll c1004tlr (by decide +kernel) c1004tll_closed c1004tlr_closed
theorem c1004trl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trl.values = true := by
  decide +kernel
theorem c1004trr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004trr.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736508967455) c1004trl c1004trr (by decide +kernel) c1004trl_closed c1004trr_closed
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38806) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 6188908777
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3f80fe33fb0333ff40f10ff7cf000c0cf030f3ffd
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 6188932777
noncomputable def c1006tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfc80074dc7bf2001d3700f60007bd07bd8001ef420f60007bd0000a7bcd2300078007bb0000000006000001ef3180000a00012319050007bd0
noncomputable def c1006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3de6f5ef780f7cb183de03df2c590780f7cb17b2003df2a400780f7cb16432001d37000000032810001798ca040f780f7cb1
noncomputable def c1006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2266803238108) c1006tll c1006tlr
noncomputable def c1006trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b280000e0dec800e97e603d80000e0e0aa00003837bde03a5f9a0f780e97e6000179a5e5800780e97e603de03a5f9990780e97e6
noncomputable def c1006trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7b20001d57d9078007627001e7bcd89c0f600f784f03de001d89def780076277bd8000287e0f60000a1f001e000189e0f78007627
noncomputable def c1006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719329098271) c1006trl c1006trr
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38806) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0xf641907c1ef7bde07bc007c1ec7bd807b19050000), c1006t⟩
theorem c1006tll_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tll.values = true := by
  decide +kernel
theorem c1006tlr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tlr.values = true := by
  decide +kernel
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2266803238108) c1006tll c1006tlr (by decide +kernel) c1006tll_closed c1006tlr_closed
theorem c1006trl_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006trl.values = true := by
  decide +kernel
theorem c1006trr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006trr.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719329098271) c1006trl c1006trr (by decide +kernel) c1006trl_closed c1006trr_closed
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 2) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38806) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 6188956777
noncomputable def c1007tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfc80074dc7bf2001d3700f60007bd07bd8001ef420f60007bd0000b799d2300078007bb0000000006000005e67180000a00012329050007bd0
noncomputable def c1007tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf79bd00000025e59ef780f7cb183de03df2c690780f7cb1652003df2a400780f7cb1a432001d37000000032810001338ca040f780f7cb1
noncomputable def c1007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2266803238108) c1007tll c1007tlr
noncomputable def c1007trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ef3383a414000287c0f6000038382a80000e0deca000038383de03a5f9a90780e97e6001e03a5f980f780e97e67bde03a5f9994800e97e6
noncomputable def c1007trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6520001d57e9078007627001f799d89deca00f784f03de001d89def7800762783d8000287c0f61ef3a1f001e000189e0f78007627
noncomputable def c1007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2127619426847) c1007trl c1007trr
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80648086) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de7799c0038000), (unpackWindows 12 3 5 0x7b28ca42907c1ef7bde07bc007c1ec7bd807b29050000), c1007t⟩
theorem c1007tll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tll.values = true := by
  decide +kernel
theorem c1007tlr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlr.values = true := by
  decide +kernel
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2266803238108) c1007tll c1007tlr (by decide +kernel) c1007tll_closed c1007tlr_closed
theorem c1007trl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trl.values = true := by
  decide +kernel
theorem c1007trr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trr.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2127619426847) c1007trl c1007trr (by decide +kernel) c1007trl_closed c1007trr_closed
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80648086) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 6317764777
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3f3303f33303fb033c3cccc203c40c20cf00300cc0c3c3cf0fc2
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 6319364777
noncomputable def c1009tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7bf204ed7720fc813b5dc83d804eef01906013bbc003f204ed770000013b9bc03d804eef00002800058c000000006000006e67180000bb99d631ef6013bbc0
noncomputable def c1009tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2de580004ceb7967b209ddf2c60c82777cb100009dcce09ef7a777cb183de9ddf2c4007a777cb10000000ca040004ce328103de9ddf2c5907a777cb1
noncomputable def c1009tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1721343653340) c1009tll c1009tlr
noncomputable def c1009trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6428000120c0f6277381f7b209dadf9a0c8276b7e603d8000120def7a76b7e683de9dadf98007a76b7e67b20002774a0c80009dd203de9dadf99907a76b7e6
noncomputable def c1009trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20f6000986f641800261bd907813b62f7b2004ed93def6000986f03de04ed8bdef7813b62f8320000289c007800062f001fb99d8be0f7813b62f
noncomputable def c1009tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115271395879) c1009trl c1009trr
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013306290) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x13b4ee600277338000), (unpackWindows 12 3 5 0x8320f641907c1ef7bde07bc007b20c83d8f7b00f60000), c1009t⟩
theorem c1009tll_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tll.values = true := by
  decide +kernel
theorem c1009tlr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tlr.values = true := by
  decide +kernel
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1721343653340) c1009tll c1009tlr (by decide +kernel) c1009tll_closed c1009tlr_closed
theorem c1009trl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trl.values = true := by
  decide +kernel
theorem c1009trr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009trr.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115271395879) c1009trl c1009trr (by decide +kernel) c1009trl_closed c1009trr_closed
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013306290) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 7725948777
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3cd03080fe30f033100c0cf000f00f1
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 7726028777
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03080fe33f833103c403c00c0cf030f03fd
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 7854244777
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe0c0c0f100c003c30f00c2
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 8494244777
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03f8cfe0ccc0f133c4c3c00c003cf0f00c2
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 8622244777
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c33333ccc0f03c40c200c003c30f00fe
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 8302884777
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30f80fef00c0f100c003c30f00f2
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 8942884777
noncomputable def c1016tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e03c40f230f833c00c003c30f0f3c
noncomputable def c1016tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf0f333fff3f0cff33f3ccc0f
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tl.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016tr.values = true := by
  decide +kernel
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 7919844777
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe0f0c0f100c003c30f00f2
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 8559844777
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfe0fccc0f03c40f200c003c30f00fe
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 9007948777
noncomputable def c1019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c8cf20ff433d3cf4c3200f433103c4ff000c0cf030f0c3d
noncomputable def c1019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3cffe303c0fe3fcbff233fbc0f
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  decide +kernel
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 10412852777
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334ccf130334c0f1300c400f1033c4333c0c0f3303c0ccc00030cc0c00330cccc3333c
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc3f300f0cc3f3303cc00c33030c03cccfe303f80cfe330f8003e300f80c3e003f83003
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 10412876777
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033703100c0c3030f00f1
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f3033c0cc03c0f80fec3f8303
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 10412932777
noncomputable def c1022tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd0fff0c031003c43ff00c0f033f0000c3303003fc033fc
noncomputable def c1022tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcf0cf0c3fc30c03c00fe03ff8003e03ff4cffd03cf83003
noncomputable def c1022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1022tl c1022tr
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1022t⟩
theorem c1022tl_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tl.values = true := by
  decide +kernel
theorem c1022tr_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022tr.values = true := by
  decide +kernel
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 2) c1022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1022tl c1022tr (by decide +kernel) c1022tl_closed c1022tr_closed
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 10412956777
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030f00f1
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f3c33f0cc03c0f80fec3f83c3
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 10988868777
noncomputable def c1024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbccd00f8c3ef0f00f100c3c3030f0ccd
noncomputable def c1024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccf3f3ccc0ff3f8c33fcf80fe33fbc33
noncomputable def c1024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1024tl c1024tr
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1024t⟩
theorem c1024tl_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tl.values = true := by
  decide +kernel
theorem c1024tr_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024tr.values = true := by
  decide +kernel
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1024tl c1024tr (by decide +kernel) c1024tl_closed c1024tr_closed
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 10988948777
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcfbc3e00f8c3e0cf80f133f4c3c00c3c30f0f3cfd
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f33cfcf3f03fffe30cc3fe33fbcfe3ffbc33
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 11052852777
noncomputable def c1026tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0313ccf3f33c3c0c7f03c000c3f0300c0f0333c
noncomputable def c1026tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3e3c0fbf03e030fbf0cd3c3c7f0f13c334003e
noncomputable def c1026tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1026tll c1026tlr
noncomputable def c1026trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30330f3f8fcfeff3fbf0feff0f800fe3c3f80cfe
noncomputable def c1026trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3c330f3cc3c300f0ccccf333fcccff00f
noncomputable def c1026tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c1026trl c1026trr
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1026t⟩
theorem c1026tll_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tll.values = true := by
  decide +kernel
theorem c1026tlr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tlr.values = true := by
  decide +kernel
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1026tll c1026tlr (by decide +kernel) c1026tll_closed c1026tlr_closed
theorem c1026trl_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trl.values = true := by
  decide +kernel
theorem c1026trr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026trr.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c1026trl c1026trr (by decide +kernel) c1026trl_closed c1026trr_closed
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 2) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 11052868777
noncomputable def c1027tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf33403ef0c40f100c3c3030f3c0d
noncomputable def c1027tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff0cccf3f3cc0fe0cf8f3efcf8c33
noncomputable def c1027t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1027tl c1027tr
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1027t⟩
theorem c1027tl_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tl.values = true := by
  decide +kernel
theorem c1027tr_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027tr.values = true := by
  decide +kernel
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1027tl c1027tr (by decide +kernel) c1027tl_closed c1027tr_closed
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 11052876777
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3e3c0fbf03efc337f0f13c334003e003c4f031fc0c4303c000c3f030fc0f0f0f1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f30f0cc3cf30f0c03cf333fcccff00ffc0cff0fe0c0cc00fe3f0fbfc3e3c3f83333
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 2) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 11052932777
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33cf0cfcc300f03ff80f3e003f830333c3f4f031003c4303c000c3f0300cff0003e
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 2) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 11052948777
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3ef0f803e30f833e33f40f1f0f4c3c00c3c30f0c7cfd
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0f33cfcf3f03fffe30cc3fe33fbcfe3ffbc33
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 11052956777
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f0cf3c303303cf800fe0cfcc00f13c3f4303c000c3f0303c0c4003e
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 2) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 11117764777
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fe30cfc0200c0c3c03c403e
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 11119364777
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf803ef0f833ef3f00f100c0c3c33f3c32
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3303cccf30cfc330ff8ffefff8cf3
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 11501124777
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf03f8c33303c30200c0c3c03c403e
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 11502724777
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfe3cf80fe30f833200f833e33c7ffc03c7c3c00c0c3cf3f0ff1
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33c0cf333c3cf303cff3ffcccf330cfc33f3cfc0f
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 12332868777
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbc0d3337ccd30c7c3100c3c3030f00f1
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ccf3f3cc00f03f80330cf8f3efcfbc33
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 12332948777
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3c30c4f31f3c3ff000c3c30fcc0c3c
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c30f3c3cccf00cc00f3ff40fe0ff8c0f
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 14127852777
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203c4ccdf337c3c33f303c00c3c3030f3cfc
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffe30fc3fe33fbcfe3ffbc3f
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 14126132777
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3c0cf3cf000c3c30fcc3ff0
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0fe30fc3023334fcd00080c2
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 14636868777
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f0cf80fe330c0f100c3c3030f0ccd
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 14828868777
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8ccdf337c3c00c3c3030f00f1
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330ffcfefcf80fe33f8cf3
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 14892868777
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef034ccdf337c3100c3c3030f00f1
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccf3f3cc0fe0cf8f3efcfbc33
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 15020868777
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f33cff3e03fbcf30cf8ccdf334c3c00c3c3003c4f3e
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 15276868777
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3e03fbccd0cf8f3ef0f00f100c3c3030f0ccd
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccfffff8cf3f3f83fe3ffbcf3
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 15340868777
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3e03f833e3337ccd3cf8cfcf3f0c3c00c3c30f0f00f1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffccf3f3ccffef3f83fefff8c3f
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 14508876777
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfc0fe33343cd3f34303
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 15148876777
noncomputable def c1047tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c0ff0ffc00f000c3c30fcc0cf0
noncomputable def c1047tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdfff00f10fc7cfc3cf3f3c33f0ffc
noncomputable def c1047tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1047tll c1047tlr
noncomputable def c1047trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffef3f83fe3ff80fe0f34fcdff34cfe
noncomputable def c1047trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c1047tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1047trl c1047trr
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1047t⟩
theorem c1047tll_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tll.values = true := by
  decide +kernel
theorem c1047tlr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tlr.values = true := by
  decide +kernel
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1047tll c1047tlr (by decide +kernel) c1047tll_closed c1047tlr_closed
theorem c1047trl_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047trl.values = true := by
  decide +kernel
theorem c1047trr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047trr.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1047trl c1047trr (by decide +kernel) c1047trl_closed c1047trr_closed
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 14508908777
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc03f3f40f133f4c3c00c3c30f0f3c3e
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 15148908777
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f80f133f7cfdf0f0cfc00c3c3030f3cfc
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccff3ffbffe33fbcfe0ffbc33
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 14125412777
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43c2fff00f133f7cfc0ff0c3c00c3c30f0f0ffc
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ff8c3f
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 14126212777
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0fe30fc30233f4ffd00083c2
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 14127012777
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43f2fff00f133f7cfc0ff0c3c00c3c30f0f0ffc
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff3ffbffe33fbcfe0ff8c3f
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 14124948777
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8cfdf3f7c3c00c3c3030f00f1
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ff8c3f
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 14124956777
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe33f80f133f7cfdf0f0cfc00c3c3030f3cfc
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3f0ff8ffefff8cff
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 15406252777
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f133c7cf130f3c3c00c3c30c0f3c31
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3f33fbcfe330bcc203f8c3f
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 15407852777
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff03f8cf2f3c8c3f3337c3103c703c00c3c3030f3ccd
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 15404852777
noncomputable def c1057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0f13c33400f13c0c7f0313c3c4333c3ccf0303c000c3f030fc0f3f33c
noncomputable def c1057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f0c0fff03f0ccfc3cfe3f3fbf0fe003f8f0fe033fbfcfe
noncomputable def c1057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1057tl c1057tr
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1057t⟩
theorem c1057tl_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tl.values = true := by
  decide +kernel
theorem c1057tr_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057tr.values = true := by
  decide +kernel
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 2) c1057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1057tl c1057tr (by decide +kernel) c1057tl_closed c1057tr_closed
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 15660868777
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c3030f3c31
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f330fcc3c0fc0feccf8f3efcfb0fe
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 15788868777
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333e3c337f0cd3c3c7f031003c7f0f1fccf0333c3ccf0303c000c3f030fc0f0f031
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33f0ccfcf33f0c0fcf0c3fc30ff03f3f3f80cfe0f3f8f0fefccf800fefc3fbfcfe
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 2) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 15916868777
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30cc3f03f8f3efcf8cc3f3340f13334c3c00c3c30f0c433e
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 15980868777
noncomputable def c1061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0cf8cf1f3c4ccdf0f3c3100c3c3030f00f1
noncomputable def c1061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ff3f8cc3fcf80fe33fbcc3
noncomputable def c1061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1061tl c1061tr
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1061t⟩
theorem c1061tl_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tl.values = true := by
  decide +kernel
theorem c1061tr_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061tr.values = true := by
  decide +kernel
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1061tl c1061tr (by decide +kernel) c1061tl_closed c1061tr_closed
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 16108868777
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e03c4ccdf337c3c00c3c3030f3c31
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcf330ffcfefcf80fe33f8cf3
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 16172868777
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef034ccdf337c3100c3c3030f00f1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fccf3f3cc0fe0cf8f3efcfbc33
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 16300868777
noncomputable def c1064t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3ccc3f03f8f3efcf8cf3f3340f13334c3c00c3c30f0c433e
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1064t⟩
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  decide +kernel
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 16428868777
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f0cffc0ffe0ccf800fe3c3ccf031003c4303c000c3f0300cff0f0cd
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 16556868777
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3efcfbc3ef334c3e0cf80f1f034c3c00c3c30f0c4ccd
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff3ccc3ff0ffffef0cc3fe33fbcfe3ff8cf3
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 16620868777
noncomputable def c1067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf8ccdf337c3100c3c3030f00f1
noncomputable def c1067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffcf3fcf80fe33ccc3f
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  decide +kernel
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 15404876777
noncomputable def c1068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f03f8cfef3fbc3f
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 15788908777
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f33fbc3e03fbcfe33f7c3103c4c3c00c3c30f0f3cfd
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 15404932777
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0cffcf0fd003f80ffe0cff0f031000c3f0300c0f000f1
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 2) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 15404948777
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0f4cfdf3f7c3100c3c3030f00f1
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ff8c3f
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 15404956777
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff03f8c3f0ffc0f133f4c3c00c3c30f0c7cfd
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part154
