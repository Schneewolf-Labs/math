import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c2988M : Machine 4 := unpackMachine4 16483353397
noncomputable def c2988tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8000de74914000379d000037ac806289aeab6540000000c8040002eab2018a2637ad952289800363c012637ad95228380001800000000060004380001800126000d8f0049aeab654
noncomputable def c2988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x11142eabac500080000e380022eabac5245037aeb151140debac52450baaeb14048aeab4318a22baad0c40488deb4310122000d0c628880034318a2237ad0c40020debac5
noncomputable def c2988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1173599827869) c2988tll c2988tlr
noncomputable def c2988trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x155d564c048806f5a3000001bd64c91455759ae445155d66b80003d755934450f5d66b80023d759ae2450f5d66b8914006f9ae44500000e38002006f9ae445001be6b800255759ae
noncomputable def c2988trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x914556c8cf445155b233d1143d6c8cf0008f5b233c9143d6c8cf000955b233c002006c8cf245001b233c048d5755a30122f5d568e288bd755a38a2355d568d114006c8cf
noncomputable def c2988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2373104104867) c2988trl c2988trr
noncomputable def c2988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 623844000654) c2988tl c2988tr
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x155d5eba806f5d5637ac0018000), (unpackWindows 6 3 5 0x22888091445048a00020000), c2988t⟩
theorem c2988tll_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tll.values = true := by
  decide +kernel
theorem c2988tlr_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tlr.values = true := by
  decide +kernel
theorem c2988tl_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1173599827869) c2988tll c2988tlr (by decide +kernel) c2988tll_closed c2988tlr_closed
theorem c2988trl_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988trl.values = true := by
  decide +kernel
theorem c2988trr_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988trr.values = true := by
  decide +kernel
theorem c2988tr_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2373104104867) c2988trl c2988trr (by decide +kernel) c2988trl_closed c2988trr_closed
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 2) c2988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 623844000654) c2988tl c2988tr (by decide +kernel) c2988tl_closed c2988tr_closed
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 11363353437
noncomputable def c2989tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xccdb5dd76e004baf75db83cdb5dd76e0f36af75db8ccda01af6e004b806bdb8ccdabdd76e333380039ac26660000e30f3380039ac0112000060000000001803cce0000603333800018099e60000e30f36806bdb8
noncomputable def c2989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xeb120126675dd4fb000000032012666bdd4fb0999806b3ec99e6bdd4fb2679d7753ec0133baee750f33eebb9d4cccfbaee7533338d7b9d40132000e750f338d7b9d4013235ee752679806b3ec
noncomputable def c2989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20358585784) c2989tll c2989tlr
noncomputable def c2989trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20075cc699e7bab9a78999eeae69e99e635b9a780026ebbadd000800012389998d6e69e2667baeead49998d7bab599e7baeead40020003aa599e6000d674999800359d99e635eead40020d7badd
noncomputable def c2989trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4cd77574f3ccf5dd5d3f333d77574fcccebdd5d3c04c806b74f3ccebdd5d3c04caf7574f3cce01add3c0002f7589300015dd624c0026eaebe600095dd73180020d6ebe6000001d624f333806b74f
noncomputable def c2989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 586636486) c2989trl c2989trr
noncomputable def c2989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 116068865) c2989tl c2989tr
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdd7635eebbaaf7500ea01ac0018000), (unpackWindows 7 3 5 0x264999ccf3ccce799c0020000), c2989t⟩
theorem c2989tll_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tll.values = true := by
  decide +kernel
theorem c2989tlr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tlr.values = true := by
  decide +kernel
theorem c2989tl_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20358585784) c2989tll c2989tlr (by decide +kernel) c2989tll_closed c2989tlr_closed
theorem c2989trl_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989trl.values = true := by
  decide +kernel
theorem c2989trr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989trr.values = true := by
  decide +kernel
theorem c2989tr_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 586636486) c2989trl c2989trr (by decide +kernel) c2989trl_closed c2989trr_closed
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 2) c2989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 116068865) c2989tl c2989tr (by decide +kernel) c2989tl_closed c2989tr_closed
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 24163353437
noncomputable def c2990tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc103f04f3fcfc3f033fcfcff3f03c0c3f3f030000c030303c0f0f0fc
noncomputable def c2990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ffffff803f30cffc0ffe0fff8003e3c3f7f0fd00ff8fffe
noncomputable def c2990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2990tl c2990tr
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2990t⟩
theorem c2990tl_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990tl.values = true := by
  decide +kernel
theorem c2990tr_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990tr.values = true := by
  decide +kernel
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 2) c2990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2990tl c2990tr (by decide +kernel) c2990tl_closed c2990tr_closed
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 3683353457
noncomputable def c2991tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4c3fd303f4f03d003f4f0fd03f043ffc0030430fc000c030300cff0c03d
noncomputable def c2991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0ffcc33f303fcc30cf0c3cc03fe03ff8fffd03ff4cffd000f803f3
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2991t⟩
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tl.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991tr.values = true := by
  decide +kernel
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 2) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 4963353457
noncomputable def c2992tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12f99e5f3000000032018aa399e5f32ea88e797cc012e39e5f32ea8e6797cc012e000df322a880037ccbaa2000df322a88000180000000006000448000180baa200006022a88e797cc
noncomputable def c2992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x266799dd545e01ceb9497566799c525d439e671551566799c5000839e677551500039c525d4000e714977800038d000199b4805517800038d0008000e6955150e799c5
noncomputable def c2992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15127041) c2992tll c2992tlr
noncomputable def c2992trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x13ccda4e2a88073cab25d53cce35897500738d654553cce358000007369300093cceed8975000089e000801ceed8002000048e545f3cceb94977cf33ae55454000227951500738d6
noncomputable def c2992trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8e67553f012f99d54fc04b8e7553f8aa239d54feea88e7553f8aa399d54fe2a8800753fbaa2001d4feea8cf33cab012e01cf2ae2a8cf33cab012f3ccf2ac04b800753f
noncomputable def c2992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206327778475) c2992trl c2992trr
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 650553801445) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x333c8e799e6601cc0018000), (unpackWindows 7 3 5 0x25eea8c55125d4a8a80020000), c2992t⟩
theorem c2992tll_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tll.values = true := by
  decide +kernel
theorem c2992tlr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tlr.values = true := by
  decide +kernel
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15127041) c2992tll c2992tlr (by decide +kernel) c2992tll_closed c2992tlr_closed
theorem c2992trl_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trl.values = true := by
  decide +kernel
theorem c2992trr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992trr.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206327778475) c2992trl c2992trr (by decide +kernel) c2992trl_closed c2992trr_closed
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 2) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 650553801445) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 6243353457
noncomputable def c2993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc13c0f4cfc103f070fc10ff0400c1c030430fc000c03030cc3f0c0c1
noncomputable def c2993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33cc3f300fcf03f33003f03fe30ffb003ec03f4003e00ffb0033
noncomputable def c2993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2993tl c2993tr
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2993t⟩
theorem c2993tl_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993tl.values = true := by
  decide +kernel
theorem c2993tr_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993tr.values = true := by
  decide +kernel
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 2) c2993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2993tl c2993tr (by decide +kernel) c2993tl_closed c2993tr_closed
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 8803353457
noncomputable def c2994tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x257803b2b32bc98eef8ac01363bbe2b2bc9bd6f8ac000000006000448000180af26000060004dbd6f8ac
noncomputable def c2994tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8bcb2bb004d80038dc000803b2bb395e5f2cacc2578bcb2b3395e2f2cacc25797cb2b32bc980038dc
noncomputable def c2994tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3942244076236) c2994tlll c2994tllr
noncomputable def c2994tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf2a001f8c40020003ba5012a001f8c7938800038d0000000c8040003d6f20100003bbc8049b8800038d
noncomputable def c2994tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe4e201df2f7938ddebcbd26e377af2f7938adebcbdaf2af5e78c404a8ef9e31af2a3be78c49b8adebcbd
noncomputable def c2994tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20062903857) c2994tlrl c2994tlrr
noncomputable def c2994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 636668652) c2994tll c2994tlr
noncomputable def c2994trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe5783bbd7540020eef5d525783bbd75495e3d6f5d52578000ef3795e0003bcd0008f5bd75795e3d6f5d5
noncomputable def c2994trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x257977ae79895e2deb9e6e578b7ae7980025debdbe2578000267b95e000099e0008b7af6f80020077dbe
noncomputable def c2994trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2994trll c2994trlr
noncomputable def c2994trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf26f5e591ebc980076470136001d91c0005deb793257801de79b95e00779e60000b7ade4c0000077793
noncomputable def c2994trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf2a01ddfcebcaddeb7f3012a01ddfcebcaadeb7f3af263be591c04d8ef9647012ab7adfcc04addeb7f3
noncomputable def c2994trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20868208199) c2994trrl c2994trrr
noncomputable def c2994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3942341589478) c2994trl c2994trr
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 668002122941) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x77cbd7900ee3bbdeb7ddeb5bd6001c0018000), (unpackWindows 8 3 5 0xe5784af004dd795012b5e4c0020000), c2994t⟩
theorem c2994tlll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlll.values = true := by
  decide +kernel
theorem c2994tllr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tllr.values = true := by
  decide +kernel
theorem c2994tll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3942244076236) c2994tlll c2994tllr (by decide +kernel) c2994tlll_closed c2994tllr_closed
theorem c2994tlrl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlrl.values = true := by
  decide +kernel
theorem c2994tlrr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlrr.values = true := by
  decide +kernel
theorem c2994tlr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20062903857) c2994tlrl c2994tlrr (by decide +kernel) c2994tlrl_closed c2994tlrr_closed
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 636668652) c2994tll c2994tlr (by decide +kernel) c2994tll_closed c2994tlr_closed
theorem c2994trll_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trll.values = true := by
  decide +kernel
theorem c2994trlr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trlr.values = true := by
  decide +kernel
theorem c2994trl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2994trll c2994trlr (by decide +kernel) c2994trll_closed c2994trlr_closed
theorem c2994trrl_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trrl.values = true := by
  decide +kernel
theorem c2994trrr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trrr.values = true := by
  decide +kernel
theorem c2994trr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20868208199) c2994trrl c2994trrr (by decide +kernel) c2994trrl_closed c2994trrr_closed
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3942341589478) c2994trl c2994trr (by decide +kernel) c2994trl_closed c2994trr_closed
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 2) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 668002122941) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 11363353457
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd3c3f40fc10fff000c13c0f43ff00c3f030f0000c030300cfc033fc
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c0ff303ff803f30c33c033e03cf8fffd3cff40ffd000f803fe
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 2) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 12643353457
noncomputable def c2996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f400c103f04f03d0ccc030fc000c030300f0c03cfc
noncomputable def c2996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c03f300c3c30cf030f803fe003f40cfd000f80c33
noncomputable def c2996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2996tl c2996tr
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c2996t⟩
theorem c2996tl_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tl.values = true := by
  decide +kernel
theorem c2996tr_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996tr.values = true := by
  decide +kernel
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 2) c2996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2996tl c2996tr (by decide +kernel) c2996tl_closed c2996tr_closed
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 16483353457
noncomputable def c2997t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c3fc00fd000f803fe003040fc1000c030300c3f0f03d
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2997t⟩
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 2) c2997t.values = true := by
  decide +kernel
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 19043353457
noncomputable def c2998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf800fd3c3f7f0fd003040fc1000c030300c3f0f03d
noncomputable def c2998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3fffc0fc30fffc0cc03f33c0fcf0ff
noncomputable def c2998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2998tl c2998tr
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2998t⟩
theorem c2998tl_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tl.values = true := by
  decide +kernel
theorem c2998tr_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998tr.values = true := by
  decide +kernel
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 2) c2998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2998tl c2998tr (by decide +kernel) c2998tl_closed c2998tr_closed
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 21603353457
noncomputable def c2999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd0c3f40fc10fff000c13c0f403fc0cff00ff0000c030300c3f00ffc
noncomputable def c2999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff00fcc30ff0cffc003e00ff83ffd0cff4f3fd3fff40ffe
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2999t⟩
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tl.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999tr.values = true := by
  decide +kernel
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 2) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 22883353457
noncomputable def c3000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd00ff40fc13c0f400fd0cff03ffc000c030300c3f000c1
noncomputable def c3000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc0ff30c3fc33ff00ff80ffe03ff4fffd000f803f3
noncomputable def c3000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c3000tl c3000tr
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3000t⟩
theorem c3000tl_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tl.values = true := by
  decide +kernel
theorem c3000tr_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000tr.values = true := by
  decide +kernel
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 2) c3000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c3000tl c3000tr (by decide +kernel) c3000tl_closed c3000tr_closed
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 24163353457
noncomputable def c3001t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30c3fc00fd000f803fe003040fc1000c030300c3f0f03d
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c3001t⟩
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 2) c3001t.values = true := by
  decide +kernel
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 25443353457
noncomputable def c3002tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fd3cff40fc13c0f400fd0cff03ffc000c030300c3f000c1
noncomputable def c3002tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc03ff0cffc0fff00fcc0ff3000f803fe03ff830ff
noncomputable def c3002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c3002tl c3002tr
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c3002t⟩
theorem c3002tl_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tl.values = true := by
  decide +kernel
theorem c3002tr_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002tr.values = true := by
  decide +kernel
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 2) c3002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c3002tl c3002tr (by decide +kernel) c3002tl_closed c3002tr_closed
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 2403353477
noncomputable def c3003tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fcc03f0c0fc0c3f3f030000c030303c0c000fc
noncomputable def c3003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f73fc1003f4cfc1c03040fc1c3f043fc1
noncomputable def c3003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c3003tll c3003tlr
noncomputable def c3003trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff8f03e00ff8303ecc3f4f0fd000fb303e
noncomputable def c3003trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3cc3cf0cf3c03cf00fcf03f330fcf03cf
noncomputable def c3003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c3003trl c3003trr
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3003t⟩
theorem c3003tll_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tll.values = true := by
  decide +kernel
theorem c3003tlr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tlr.values = true := by
  decide +kernel
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c3003tll c3003tlr (by decide +kernel) c3003tll_closed c3003tlr_closed
theorem c3003trl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trl.values = true := by
  decide +kernel
theorem c3003trr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trr.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c3003trl c3003trr (by decide +kernel) c3003trl_closed c3003trr_closed
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 3683353477
noncomputable def c3004tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3201000038ac80404980036c4012637d5b10049d5f56c49b66000daf26d98df56bc0000000060004380001809b4e00006026d9d5f56bc
noncomputable def c3004tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20df58cd24da37d6335b340df57c524d157d5f15b3455f57c524d0000df15b3400037c50008000e274936800389d6cda000e2749340df57c5
noncomputable def c3004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90354177) c3004tll c3004tlr
noncomputable def c3004trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1b36806f9d624dafabe75800200719ae0008fac66b8936806f9d600080000e38936800038e000957d6334936d5f58cd6cdb57d6335b36800038e
noncomputable def c3004trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b66fac50dc04980714379b6601c50dc049beb14379b6601bea8c049beafaa3000001c564c0003eb1593012601bea8e6d9beafaa3
noncomputable def c3004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870121335254) c3004trl c3004trr
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870070241485) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xabea37d5f5880717d5e01bc0018000), (unpackWindows 6 3 5 0x26d980936cda49b40020000), c3004t⟩
theorem c3004tll_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tll.values = true := by
  decide +kernel
theorem c3004tlr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tlr.values = true := by
  decide +kernel
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90354177) c3004tll c3004tlr (by decide +kernel) c3004tll_closed c3004tlr_closed
theorem c3004trl_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004trl.values = true := by
  decide +kernel
theorem c3004trr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004trr.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870121335254) c3004trl c3004trr (by decide +kernel) c3004trl_closed c3004trr_closed
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 2) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870070241485) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 6243353477
noncomputable def c3005tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f700fd0ff070fc133f073fc1c030730fc00307f030000c030300c3f00fc1
noncomputable def c3005tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cfccf3f000fc0fccc3f33033cc3fe000cc03fe000f8f03ec0ff803f3
noncomputable def c3005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3005tl c3005tr
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3005t⟩
theorem c3005tl_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tl.values = true := by
  decide +kernel
theorem c3005tr_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005tr.values = true := by
  decide +kernel
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 2) c3005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3005tl c3005tr (by decide +kernel) c3005tl_closed c3005tr_closed
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 11363353477
noncomputable def c3006tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26d380036bc0126000daf26d8beafaa00122fabea80ed8beafaa03b4e000daf0048806faa03b6201bea80ed380001800000000060004380001809b4e00006026d8806faa0
noncomputable def c3006tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20df57c569da37d5f15a76800379d000157ac804002000379d24da000de74049d5f56bc0000000c804ed3d5f56bc9b4e37d5af00498df56bc9b4f57d5af00000deb201
noncomputable def c3006tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018861409980) c3006tll c3006tlr
noncomputable def c3006trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23eaf9ae000837a2338936d5e889e24da37a2279a76d5e889e000801be6b9a76800038e24da0000e38936d5f57c5000957d5f15a76d5f57c500080000e39a768de889e
noncomputable def c3006trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b4efabd0dc049beaf4379b4e01bd0dc049806f4373b4efabd0dc000006f5930000fabd64da76beaf3d669da01bcf58936806f3d624dafabcf58ed3806f437
noncomputable def c3006tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 626952398) c3006trl c3006trr
noncomputable def c3006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 633119659973) c3006tl c3006tr
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2afa8df57d5e01bc0018000), (unpackWindows 7 3 5 0x24c936b4ed9b4e769c0020000), c3006t⟩
theorem c3006tll_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tll.values = true := by
  decide +kernel
theorem c3006tlr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tlr.values = true := by
  decide +kernel
theorem c3006tl_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018861409980) c3006tll c3006tlr (by decide +kernel) c3006tll_closed c3006tlr_closed
theorem c3006trl_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trl.values = true := by
  decide +kernel
theorem c3006trr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006trr.values = true := by
  decide +kernel
theorem c3006tr_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 626952398) c3006trl c3006trr (by decide +kernel) c3006trl_closed c3006trr_closed
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 633119659973) c3006tl c3006tr (by decide +kernel) c3006tl_closed c3006tr_closed
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 12643353477
noncomputable def c3007tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xed3c110aa03b4ef442a826d3bd10aa03b4f0abea80ed3beafaa09b4efabea826d3c2afaa03b4e8abea80ed3806faa09b4e01bea80ed380001800000000060004380001809b4e00006026d3a2afaa0
noncomputable def c3007tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b4f57d5af26d3d5f56bc9b4e37d5af0049c1156bc3b4e37d5af00498df56bc3b4f0455af26d3bd156bc0126f455af004980036bc3b4e000daf26d380036bc3b4ef455af26d3c1156bc
noncomputable def c3007tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2668182440608) c3007tlll c3007tllr
noncomputable def c3007tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc8040000deb2019b4e8822b00049d5e8ac03b4e8822b00049a208ac03b4f57a2b026d38de8ac0012637a2b00049a2156bc3b4e8855af26d3a2156bc3b4e37a2b026d3d5e8ac0
noncomputable def c3007tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x69da8855e74936a21579d69db57d5e75a768df579d24da37d5e74936d5f579d69db0455e75a76bd1579d24daf455e75a76800379d0000882c804002000379d24da000de74936c11579d
noncomputable def c3007tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90092033) c3007tlrl c3007tlrr
noncomputable def c3007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19820140220) c3007tll c3007tlr
noncomputable def c3007trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x69db57a0f58936d5e83d669da37a0f580023d109ae000904426b89368de83d60008fabe6b8002006f9ae00088abe6b9a76800038e00090455f34002000038e24da0000e3800242af9ae
noncomputable def c3007trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x24db0440f58000006f59324daf440f58936c2af3d669daf440f59a76c1103d624dafabcf58936a2af3d669dafabcf58936806f3d624da8820f59a76806f3d669da8abcf59a76c2af3d6
noncomputable def c3007trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1818551682006) c3007trll c3007trlr
noncomputable def c3007trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9b4e8abd0dc049a2af437012601bd0dced3806f4379b4e01bd0dced3a2af43769da882207da76d5e881f24db57a207da768de881f0000f44164c000411059324da37a207c936a20881f
noncomputable def c3007trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x957a213c002220884f012704410dced3c1104379b4f04410dc0020de884f9b4ef4410dc049c2af4373b4ef4410dced3c2af4379b4efabd0dc049beaf4379b4f0abd0dc049bd10437
noncomputable def c3007trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1018912502839) c3007trrl c3007trrr
noncomputable def c3007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36369811) c3007trl c3007trr
noncomputable def c3007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600922061) c3007tl c3007tr
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x442b57d46fac1157a2b0441e8842af7d5e8abc037a208abd037a00018000), (unpackWindows 7 3 5 0x24c936b4ed9b4e769c0020000), c3007t⟩
theorem c3007tlll_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlll.values = true := by
  decide +kernel
theorem c3007tllr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tllr.values = true := by
  decide +kernel
theorem c3007tll_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2668182440608) c3007tlll c3007tllr (by decide +kernel) c3007tlll_closed c3007tllr_closed
theorem c3007tlrl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlrl.values = true := by
  decide +kernel
theorem c3007tlrr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlrr.values = true := by
  decide +kernel
theorem c3007tlr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90092033) c3007tlrl c3007tlrr (by decide +kernel) c3007tlrl_closed c3007tlrr_closed
theorem c3007tl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19820140220) c3007tll c3007tlr (by decide +kernel) c3007tll_closed c3007tlr_closed
theorem c3007trll_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trll.values = true := by
  decide +kernel
theorem c3007trlr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trlr.values = true := by
  decide +kernel
theorem c3007trl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1818551682006) c3007trll c3007trlr (by decide +kernel) c3007trll_closed c3007trlr_closed
theorem c3007trrl_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trrl.values = true := by
  decide +kernel
theorem c3007trrr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trrr.values = true := by
  decide +kernel
theorem c3007trr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1018912502839) c3007trrl c3007trrr (by decide +kernel) c3007trrl_closed c3007trrr_closed
theorem c3007tr_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36369811) c3007trl c3007trr (by decide +kernel) c3007trl_closed c3007trr_closed
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 2) c3007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600922061) c3007tl c3007tr (by decide +kernel) c3007tl_closed c3007tr_closed
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 15203353477
noncomputable def c3008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdfc3f000c103f0430fc000c03030fc0c0f0fc
noncomputable def c3008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ff00fcc33ff3cffff03efc3f4003e3c0f803fe
noncomputable def c3008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3008tl c3008tr
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3008t⟩
theorem c3008tl_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tl.values = true := by
  decide +kernel
theorem c3008tr_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008tr.values = true := by
  decide +kernel
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 2) c3008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3008tl c3008tr (by decide +kernel) c3008tl_closed c3008tr_closed
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 16483353477
noncomputable def c3009t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30cffcf03e3c3f4003e00ff800c103f07f030000c030300c3f000fd
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3009t⟩
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 2) c3009t.values = true := by
  decide +kernel
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 19043353477
noncomputable def c3010tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf800fd3c3f7f0fd0c3f000c1000c03030fc0c00fc1
noncomputable def c3010tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3fffc3fc33ff3cffff03f00ffbf03300fccf0ff
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3010t⟩
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tl.values = true := by
  decide +kernel
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010tr.values = true := by
  decide +kernel
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 2) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 21603353477
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1003f7fffc0fff0fffc00304f0fcfc3f3f030000c030300c3f00ffc
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3fffcff803f30cffc03fe0cff8f03efc3f4003efc0f8f3fe
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 2) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 22883353477
noncomputable def c3012tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9b6637a5af26d980036bc012237a5af22d98de96bc9b4e000060004880036bc0000000060004380001808b4e00006022d980036bc
noncomputable def c3012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x897a5f14916800379d6cda000de740020de97c5000037ac80400025eb2018b6697a5af26d9a5e96bc0000000c804002000379d
noncomputable def c3012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19501323964) c3012tll c3012tlr
noncomputable def c3012trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6cdaf4be698916806f9a66cda01be698916bd2f9a600080000e38916800038e6cda37a5f34916a5e97cd6cda97a5f35b36800038e
noncomputable def c3012trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26d9bd2f4b79b6601bd2dc048bd2f4b78b66f4bd2dc048806f4b70008f4be2b8000006f5930000f4bd64e2d9806f4b7
noncomputable def c3012tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537327790) c3012trl c3012trr
noncomputable def c3012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624529676237) c3012tl c3012tr
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1e97806f4bd237a40018000), (unpackWindows 7 3 5 0x136ce2d980916cda48b40020000), c3012t⟩
theorem c3012tll_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tll.values = true := by
  decide +kernel
theorem c3012tlr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tlr.values = true := by
  decide +kernel
theorem c3012tl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19501323964) c3012tll c3012tlr (by decide +kernel) c3012tll_closed c3012tlr_closed
theorem c3012trl_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012trl.values = true := by
  decide +kernel
theorem c3012trr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012trr.values = true := by
  decide +kernel
theorem c3012tr_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537327790) c3012trl c3012trr (by decide +kernel) c3012trl_closed c3012trr_closed
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 2) c3012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624529676237) c3012tl c3012tr (by decide +kernel) c3012tl_closed c3012tr_closed
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 25443353477
noncomputable def c3013tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12698a6b1275ba629ac4012637a6b1275b8de9ac4bd6e37a6b1004980036bc9d6e000daf26d38000180000000006000438000180bb4e0000602f5b80036bc
noncomputable def c3013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x93a806fba6adea01bee98002000038e24da0000e3ab76800038e0008000de74936800379d0000000c8040000deb201000098ac806b76800379d
noncomputable def c3013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254417267396) c3013tll c3013tlr
noncomputable def c3013trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9d6e01bd2def5b806f4b70000f4c564c0004531593012601bd2dc0023d319ae000914c66bab7ac531ba6adeaf4c6e9893ac531ba6000801be6b8000006f593
noncomputable def c3013trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x93aa6298dfadea98a637ef5bc5314d724ea37a637eb7a8de98dfbd6ef4c535c049c5314d7000898a633c049bd314d79d6ef4c535e75bc5314d7
noncomputable def c3013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 551459023) c3013trl c3013trr
noncomputable def c3013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634242931622) c3013tl c3013tr
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x114c5e98806f4c5237a40018000), (unpackWindows 9 3 5 0x5eb79d6f5bd493a8093adda49b40020000), c3013t⟩
theorem c3013tll_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tll.values = true := by
  decide +kernel
theorem c3013tlr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tlr.values = true := by
  decide +kernel
theorem c3013tl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254417267396) c3013tll c3013tlr (by decide +kernel) c3013tll_closed c3013tlr_closed
theorem c3013trl_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013trl.values = true := by
  decide +kernel
theorem c3013trr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013trr.values = true := by
  decide +kernel
theorem c3013tr_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 551459023) c3013trl c3013trr (by decide +kernel) c3013trl_closed c3013trr_closed
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 2) c3013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634242931622) c3013tl c3013tr (by decide +kernel) c3013tl_closed c3013tr_closed
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 24163353497
noncomputable def c3014tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c3f3f0fc0cff3f03c000c030303c0f030fc
noncomputable def c3014tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f8003e0c3f8f0fd003040fc1003f7f0fd
noncomputable def c3014tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c3014tll c3014tlr
noncomputable def c3014trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff83ffe3fffbf3fe00ff833fe3cff80ffe
noncomputable def c3014trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ff00fccf03ffc0fff0ff
noncomputable def c3014tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c3014trl c3014trr
noncomputable def c3014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c3014tl c3014tr
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3014t⟩
theorem c3014tll_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tll.values = true := by
  decide +kernel
theorem c3014tlr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tlr.values = true := by
  decide +kernel
theorem c3014tl_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c3014tll c3014tlr (by decide +kernel) c3014tll_closed c3014tlr_closed
theorem c3014trl_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014trl.values = true := by
  decide +kernel
theorem c3014trr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014trr.values = true := by
  decide +kernel
theorem c3014tr_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c3014trl c3014trr (by decide +kernel) c3014trl_closed c3014trr_closed
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 2) c3014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c3014tl c3014tr (by decide +kernel) c3014tl_closed c3014tr_closed
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 1187513237
noncomputable def c3015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0fd0f0803e03303cc00c0c3000300c1
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3015t⟩
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  decide +kernel
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 1187513257
noncomputable def c3016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f30ff43c200f80c100f40cc00c0c300f300fd
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3016t⟩
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  decide +kernel
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 1187513277
noncomputable def c3017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40c1cf30fccc3070cc3330c0c00c0c3003303cc
noncomputable def c3017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff30ffb3fe0fcf03e03f8fc20f0b3c200fb0fe
noncomputable def c3017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c3017tl c3017tr
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3017t⟩
theorem c3017tl_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tl.values = true := by
  decide +kernel
theorem c3017tr_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017tr.values = true := by
  decide +kernel
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c3017tl c3017tr (by decide +kernel) c3017tl_closed c3017tr_closed
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 1187513477
noncomputable def c3018tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c1003f400c13cff3f3fc3c304f03cfc0f03030000c3c030cc0c003fc
noncomputable def c3018tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f33fffbfffe00fcc30fefc3f8003efc0080fc2f00f83ffe
noncomputable def c3018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c3018tl c3018tr
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c3018t⟩
theorem c3018tl_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018tl.values = true := by
  decide +kernel
theorem c3018tr_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018tr.values = true := by
  decide +kernel
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 2) c3018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c3018tl c3018tr (by decide +kernel) c3018tl_closed c3018tr_closed
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 1187833237
noncomputable def c3019tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c1cf30ccc0f30fcc033300c3030c3000c303000330cc
noncomputable def c3019tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff3cffb0fe0ff83f3c0f8fc200f83c203f70fdcf080fe
noncomputable def c3019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c3019tl c3019tr
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3019t⟩
theorem c3019tl_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tl.values = true := by
  decide +kernel
theorem c3019tr_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019tr.values = true := by
  decide +kernel
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c3019tl c3019tr (by decide +kernel) c3019tl_closed c3019tr_closed
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 1187833257
noncomputable def c3020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f73fdc30703d03f4fccc004c0c00c0c3033300c1
noncomputable def c3020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfccff3cff8cf30fcc0fec3f8fc20f0b3c200f83fe
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3020t⟩
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tl.values = true := by
  decide +kernel
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tr.values = true := by
  decide +kernel
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 1187833277
noncomputable def c3021tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00b0c103f70fd3330fcc00c0c3030300c1
noncomputable def c3021tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fcc3fecff83f3c0f80fecf08fc200fb0fe
noncomputable def c3021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c3021tl c3021tr
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3021t⟩
theorem c3021tl_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tl.values = true := by
  decide +kernel
theorem c3021tr_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021tr.values = true := by
  decide +kernel
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c3021tl c3021tr (by decide +kernel) c3021tl_closed c3021tr_closed
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 3747993217
noncomputable def c3022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00f80f30fcc0fd0ff40c100c0c3000f43c2
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3022t⟩
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 1) c3022t.values = true := by
  decide +kernel
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 8867993217
noncomputable def c3023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0fcc0cf00f83fd0f0833e0304cf03fc033000c0c303cc00fd
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3023t⟩
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  decide +kernel
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 16547993217
noncomputable def c3024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff0f0803e0fcc0fd33f40c100c0c3030f4ffd
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3024t⟩
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  decide +kernel
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 1188313217
noncomputable def c3025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e0fcc3c203f43fd00f8cf03fc033000c0c303cc00c1
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3025t⟩
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 1) c3025t.values = true := by
  decide +kernel
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 1189113237
noncomputable def c3026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3070c13f303cccf33fcc33300ccc33000c00c0c30c033ccc
noncomputable def c3026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff30fccffefffb3f30ffbff200fb3f2c3f43f23fcb3fe
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3026t⟩
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tl.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tr.values = true := by
  decide +kernel
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 1189113257
noncomputable def c3027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f300fb3fd0fc83fe03f40c1c0f4ccc00c0c303f330fd
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3027t⟩
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  decide +kernel
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 1189113277
noncomputable def c3028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30320fc80fd03070c1c3f7ccc3f30c0c00c0c303333fcc
noncomputable def c3028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33ffbffecfcf0fe0ff803e3fcbff2c0fb3fe
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3028t⟩
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tl.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028tr.values = true := by
  decide +kernel
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 1) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 8869273217
noncomputable def c3029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c33e0fcc3f20ff4ffd00f80fd3fc00c13cc003030c033033c0cfd
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c3029t⟩
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  decide +kernel
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 10149273217
noncomputable def c3030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00f80f20fc83f333f4c3d03f430100c0c300304ffd
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c3030t⟩
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  decide +kernel
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 1189433237
noncomputable def c3031tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf0300ccc33000c00c303030c300c
noncomputable def c3031tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307fcc0f333cc3f300c1
noncomputable def c3031tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3031tll c3031tlr
noncomputable def c3031trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f803ec0f8ff2c3f43f2cfcbff2
noncomputable def c3031trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfffe0ffb3fe3ff83f3
noncomputable def c3031tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c3031trl c3031trr
noncomputable def c3031t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3031tl c3031tr
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3031t⟩
theorem c3031tll_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tll.values = true := by
  decide +kernel
theorem c3031tlr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tlr.values = true := by
  decide +kernel
theorem c3031tl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3031tll c3031tlr (by decide +kernel) c3031tll_closed c3031tlr_closed
theorem c3031trl_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031trl.values = true := by
  decide +kernel
theorem c3031trr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031trr.values = true := by
  decide +kernel
theorem c3031tr_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c3031trl c3031trr (by decide +kernel) c3031trl_closed c3031trr_closed
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3031tl c3031tr (by decide +kernel) c3031tl_closed c3031tr_closed
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 1189433257
noncomputable def c3032tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004fccff30ccc00c0c30f033ccc
noncomputable def c3032tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c803230cb0fdc30703d03f73fd
noncomputable def c3032tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c3032tll c3032tlr
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcfcf3fff8cf30fcf3fef3f83fe00fb3f23fcbff233f8ffe
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3032t⟩
theorem c3032tll_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tll.values = true := by
  decide +kernel
theorem c3032tlr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tlr.values = true := by
  decide +kernel
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c3032tll c3032tlr (by decide +kernel) c3032tll_closed c3032tlr_closed
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 1189433277
noncomputable def c3033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8c32f0cb0fdc3040fdc0cbfccf330fccf03003030c0c0c33300c1
noncomputable def c3033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3cfccff3fffb3fe3ff83f3f3fb0fe33f803e3fcbff2c0f83fe
noncomputable def c3033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3033tl c3033tr
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c3033t⟩
theorem c3033tl_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tl.values = true := by
  decide +kernel
theorem c3033tr_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033tr.values = true := by
  decide +kernel
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3033tl c3033tr (by decide +kernel) c3033tl_closed c3033tr_closed
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 1189433337
noncomputable def c3034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c33c0ff000c0c303cc000c
noncomputable def c3034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc33e33f8ffe0ff43f2ff300c103f403e
noncomputable def c3034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c3034tl c3034tr
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3034t⟩
theorem c3034tl_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tl.values = true := by
  decide +kernel
theorem c3034tr_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034tr.values = true := by
  decide +kernel
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c3034tl c3034tr (by decide +kernel) c3034tl_closed c3034tr_closed
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 1189433537
noncomputable def c3035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c0c300fc00fc
noncomputable def c3035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe0ff8ffe0fc803e03043c103f40fe
noncomputable def c3035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c3035tl c3035tr
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3035t⟩
theorem c3035tl_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tl.values = true := by
  decide +kernel
theorem c3035tr_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tr.values = true := by
  decide +kernel
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c3035tl c3035tr (by decide +kernel) c3035tl_closed c3035tr_closed
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 1189433577
noncomputable def c3036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30fc803e33fbffc0307c3c00c0c30f3f00fd
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3036t⟩
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  decide +kernel
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 16549593217
noncomputable def c3037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff0fc803e0fcc0fdf3f40c100c0c30f0f7ffd
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3037t⟩
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  decide +kernel
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 1189913237
noncomputable def c3038tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0c3fc000cc0303f000c303030c33f0
noncomputable def c3038tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33040c1c3073ccc330ccc0f30fcc
noncomputable def c3038tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c3038tll c3038tlr
noncomputable def c3038trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2cff43f2cfcb0fdcf04fc103f43fd
noncomputable def c3038trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fec0f80fec3fb3fe
noncomputable def c3038tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3038trl c3038trr
noncomputable def c3038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c3038tl c3038tr
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3038t⟩
theorem c3038tll_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tll.values = true := by
  decide +kernel
theorem c3038tlr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tlr.values = true := by
  decide +kernel
theorem c3038tl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c3038tll c3038tlr (by decide +kernel) c3038tll_closed c3038tlr_closed
theorem c3038trl_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038trl.values = true := by
  decide +kernel
theorem c3038trr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038trr.values = true := by
  decide +kernel
theorem c3038tr_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3038trl c3038trr (by decide +kernel) c3038trl_closed c3038trr_closed
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c3038tl c3038tr (by decide +kernel) c3038tl_closed c3038tr_closed
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 1189913257
noncomputable def c3039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccccfc0ff030330f000c0c3003c03f0
noncomputable def c3039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c1cf30fccc0070c1
noncomputable def c3039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c3039tll c3039tlr
noncomputable def c3039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc83f2cfcb3fd03f70fd0ff4032
noncomputable def c3039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcf3fe03fb0fe0ff8cf3
noncomputable def c3039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c3039trl c3039trr
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3039t⟩
theorem c3039tll_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tll.values = true := by
  decide +kernel
theorem c3039tlr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tlr.values = true := by
  decide +kernel
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c3039tll c3039tlr (by decide +kernel) c3039tll_closed c3039tlr_closed
theorem c3039trl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039trl.values = true := by
  decide +kernel
theorem c3039trr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039trr.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c3039trl c3039trr (by decide +kernel) c3039trl_closed c3039trr_closed
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 1189913277
noncomputable def c3040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f043c1cf040c1cf30fccc304ccc3fc0c0c0fc003030c0cf0cfc03cc
noncomputable def c3040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecff803ecfc8ff2c0cb0fd0ff73fd0fcb03e
noncomputable def c3040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3040tl c3040tr
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3040t⟩
theorem c3040tl_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tl.values = true := by
  decide +kernel
theorem c3040tr_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040tr.values = true := by
  decide +kernel
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3040tl c3040tr (by decide +kernel) c3040tl_closed c3040tr_closed
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 1190073237
noncomputable def c3041tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc330c0c033000c00c303030c300c
noncomputable def c3041tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf04cc10f040c10f333cc3f330c1
noncomputable def c3041tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c3041tll c3041tlr
noncomputable def c3041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfcc3fe03fb0fecff803ecfc8ff2cff40fdc3f43fd0fcb03e
noncomputable def c3041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c3041tl c3041tr
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3041t⟩
theorem c3041tll_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tll.values = true := by
  decide +kernel
theorem c3041tlr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tlr.values = true := by
  decide +kernel
theorem c3041tl_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c3041tll c3041tlr (by decide +kernel) c3041tll_closed c3041tlr_closed
theorem c3041tr_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041tr.values = true := by
  decide +kernel
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c3041tl c3041tr (by decide +kernel) c3041tl_closed c3041tr_closed
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 1190073257
noncomputable def c3042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3f043c1cf0703d0304fccc004c0c00c0c3033330c1
noncomputable def c3042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfccff333cc3fecff83f303f8ff200f83f2cff4032cfcb0fe
noncomputable def c3042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c3042tl c3042tr
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3042t⟩
theorem c3042tl_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tl.values = true := by
  decide +kernel
theorem c3042tr_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042tr.values = true := by
  decide +kernel
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c3042tl c3042tr (by decide +kernel) c3042tl_closed c3042tr_closed
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 1190073277
noncomputable def c3043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f43fd3f043c1cf040fdc304fcc0304c0c00c0c303330cc1
noncomputable def c3043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f33fcf3fec3f83fe0fcc03ec0fb3f2c0c83f23fc80fe
noncomputable def c3043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c3043tl c3043tr
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c3043t⟩
theorem c3043tl_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tl.values = true := by
  decide +kernel
theorem c3043tr_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043tr.values = true := by
  decide +kernel
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c3043tl c3043tr (by decide +kernel) c3043tl_closed c3043tr_closed
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
