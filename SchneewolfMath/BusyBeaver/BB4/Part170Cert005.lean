import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c253M : Machine 4 := unpackMachine4 2766053217
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1978ca04bb602d1fc8ded80b47f200000003281015967aff20bb600cffc8000000006000003f2f180000a0b3f2c37b600cffc8
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bdda3fdb1def667ff6c405dda3fdb12ef768ff6c405d99ffdb1db240002a640560006ea1000af5ff6c4bbd99ffdb1
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94345109) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xace8000b1a64aa0000c08002800060e000afcbd83805600167f5db240019f576c90000ad92b240b3d794ac40000302
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37b600169472ed80b3e4bf7b6000693f015967e64ff7bd82d167e2ef6033d9fb7bd80cf67e2ef60b459f80560000403
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25193002622) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3764807362749) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x59f9002c0b45f9782cf019f67ac0030000), (unpackWindows 9 3 5 0x6f7b2ef602ef6c96f6c2ed802b00028000), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94345109) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25193002622) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3764807362749) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 4046053217
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbaaed9b66a0aabb66d9a872aed9b66a1ca7366d9a8000ad9b66a0aa7366d9a8ba9cd9b66a1cab820d9a8ba9c08366a0aab820d9a82a9c08366a000000001800000d9b4600002820d9a8729c08366a2eab820d9a8
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15506cdb754e500106dd55d40041b755754db3bb9015536ceee54e54db3bb901540041b554e541b3bb955d40042ee405541b3bb90154001aa840004da3281000106cda540004db369553940042ee557541b3bb9
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aae0835539ca7020d54eba9c083553aeab8000842ba9c0002109cab80008422a9c0835538aaa800081a000a0001438002b66d50e55d536cdb7557541b36dd015536cdb754e54db36dd2a900000c09ca70000842
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x55d536cdcdc0554db3737539536cdcdd4e541b373755d40041cdc05541b373755d506cdcdc055000040372aed9b553aeabb66d54eba9cd9b553aeab820d54e2a9cd9b5539ca7366d54e2aaed9b55394e50010737
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970184181070) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435930146525) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d9c1b30020d9b41068000), (unpackWindows 11 3 5 0x1755dcab9557ba9ce538aa72aea539402a80028000), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970184181070) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435930146525) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 5326053217
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154001b684002c9fdca90001778ca05506024fec00000000ca0400049f7795fe54093fb00b95024fec0ce54093fb00002824fba8000000006000003eef1800154093fb021f5024fec0
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20c80006dd101540049fb72a80006dd1faa127f7ec4aa80006dd1faa0001b74550fc9fdca92aa127f7ec7f9cc9fdca92e7327f72a739cc9fdca987f327f72a72a849fdfb1
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24907865257) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e72093d5db39c824f57664360002468aad800091a5436000246805c824f576000a000143950a000030264280000c0a0c800127edcaa00049fb7ea800127ed2a900000c08002beef50e
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20c80000a4b2aa0093d97f2a80000a4b5418004a0fc05549f783ffaa0000292f395001283ffe54004a0fc055000040387f2093d5d950f824f5762e54004a0fe1f5001283f
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4371339605366) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732291999725) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x49f70024fbbc1278000), (unpackWindows 18 3 5 0x150fc3f9fe739ce4b9c80b98321f5432a8155054190fabf95672a2e5402a80028000), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24907865257) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4371339605366) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732291999725) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 7886053217
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d033f4c031003c40ff10c3c003f0000c033300fcc00ff0
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf0cf383fcec000b30020c038c003
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 10446053217
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4c03d00fc4cf31003c40ff1330c40ff0300c430f0000c000f00f3c0c331
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3302ccc0b3c02c30083c02c0c0b00020c008cf3d330f4c33d00ff73002
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3383cce0c03b0fc2cff083c0ec0f0b0cc2cf30b00c20fc0b3f02cc30b33c2
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf30c3ccf0f3333ccf033003ccc030ff38c00330c0ccc0f
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 16846053217
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd00ff40ff1300f4c3fd300c43ff0cffc330f0000c030f003fc000f1
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03fcff38c003303fc33ceccf3b300ecc008300ecc3383fce
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 20686053217
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff400f103fc4c03d03fc03ff0000c030f00cfc0c031
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff3000cc0ff30ffc33cec000b30020c0383fce
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 23246053217
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c2c000b300203cf4c03d00cf403fd00fc4c031003c40cf0000c030f003fc00ff1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff33cfcc03f30cfcc0ff0ff383cce0cf38300e0cf083fc20c338c003
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 24526053217
noncomputable def c261tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x318e0006dd1de38001b74400049f77950000000ca040005de32810154001b68718c024fbf0c6f0093efc0002824fba8000000006000003eef1802e30093efc37bc024fbf0
noncomputable def c261tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050e000afbbd438aa40000302c6380049fb778e00127edc7280000c0b1bdc9f7de1def727df784b8dc9f7de12e3127df78718c49f7de1c63727df78405500127ed
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24773623265) c261tll c261tlr
noncomputable def c261trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb8d8251c2bc63609470af7bd824f55ec636093d57b1bd824f55e0154000100f7bc0012e46017127df91b18c0012e46c7360002468b8c024fe36c6f0004b918b8d824f55e
noncomputable def c261trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e3009471cf18c0251c73de38000292cb8e024f6df017127b71cf18e00128bf015527de2ff1b500128bfdef609470ac002bef1c2bded4004a2ff18e0000a4b
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3418125311019) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733768321306) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x49f70024fbbc1278000), (unpackWindows 14 3 5 0x378e631cdef78def18d971bdef18de318c1718017002a80028000), c261t⟩
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tll.values = true := by
  decide +kernel
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlr.values = true := by
  decide +kernel
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24773623265) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trl.values = true := by
  decide +kernel
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trr.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3418125311019) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733768321306) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 206061217
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b003300b03d0008c0ef3c70f133c703100c003103c403d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 206069217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300e3000c0cc2cc00830c20f308c03d00cf40331000c0c031003c70002
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 206077217
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x803dc0f40f100c0031c0c70f1
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c003003b00e303b003
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 20686597217
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3cf00fc30f000c0c3003c0cf0
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ff1ffc43f1ffc00f1c3c73f1
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e333bfcd0f373cd3f34032
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3b00300fc0ff
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 206613217
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf10f3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c30000cf30efcc38c0030cc3b000e0c03800320033700cdc00cb330e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 206621237
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f03033100c303030c3331
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3c8c0ef038032f3c40cdc334cf2
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 206621257
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ada139d8016a39ce760b9aced09d8016b69da702afa80039d8016a01ce76005a8e769c0016b09da701883800018000000000601453800018066ea000143005ace769c0
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x169da056aa28003b1d00013b420577550076815000139da054000000328100016840a0405aced39d8016b39ce76005ada739d8dd540000a040004ed0281
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24363088344) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ced3b55000b09da194002ce73b55000a39ced54002c273b55000b69ced54acdced0b55dd5e01ced54002c2d0cb1015801db6859ba8ed07a966ea39da0f405cda13b55
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b36000eb680560000403000b09dab08002ce76ac2000b69dab0b7578076ac20173685ab08002800060eaa8a0000e08ac40000382000b3b42b080028e76ac2
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23179913325) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739808131869) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb4ed39da13b0e76b42c01da769da739ce709cc739da1300e73b400018000), (unpackWindows 10 3 5 0xacd80b966ebbabc0566eaa2b1155140028000), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24363088344) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23179913325) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739808131869) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 206621277
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2303b03203370cd00c8cf2
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 206621297
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf2303803203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 206621337
noncomputable def c271tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc300f0c30c30fc0c00c30330c03030cc0c0c030000c30030f00c0f030
noncomputable def c271tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00c3c0f0f0fc3c03f303fcc0f330ff0c03330fccc3ff30
noncomputable def c271tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64560) c271tllll c271tlllr
noncomputable def c271tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300c3c033c00cc0030c00c0c030fff0fffc3f3f00cfc0f3f00ffc0000c
noncomputable def c271tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33330cff030030cc0c303c0ccf030cc0c030330c0cf3030fc0c
noncomputable def c271tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c271tllrl c271tllrr
noncomputable def c271tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c271tlll c271tllr
noncomputable def c271tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc3cf303ccc0c330f0cc3f3333f0c3fc330f0cfcc300f0c0fc33ff0c
noncomputable def c271tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30c4cc313c0c7f031030c7c0310c0c700313ff300031300c73031
noncomputable def c271tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c271tlrll c271tlrlr
noncomputable def c271tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33103cc73331f0cc433313ccc40331c0cc4fc310f0c73c31ff0c4c331
noncomputable def c271tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x37000dcc3c4f0f1fc3c4c0f1f03c400f133cc7cf31c03c430f1
noncomputable def c271tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c271tlrrl c271tlrrr
noncomputable def c271tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c271tlrl c271tlrr
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c271tll c271tlr
noncomputable def c271trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0dff0343c0d33037cc0dcf037f00d03037300df0034300d3c0370c0d
noncomputable def c271trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c343f0d03c370f0d33c37330d3cc37c30dc0c34c30d0cc37f30d
noncomputable def c271trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c271trlll c271trllr
noncomputable def c271trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccd0f337f0cdcc334f0cd03334c0cdf033400cd3fc37ff0dc033430cd
noncomputable def c271trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff373fcdfcf340fcdc3f3433cdccf3403cd3f337fccdc0f34f3cd
noncomputable def c271trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c271trlrl c271trlrr
noncomputable def c271trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c271trll c271trlr
noncomputable def c271trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303320ccc8fc320f0cb3c32ff0c8f032fc0c83032fff370032cc0cb0c32
noncomputable def c271trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cbf0f2c03c830f2cc3cb3f323fccb0f323cccbf3320fccbff32
noncomputable def c271trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c271trrll c271trrlr
noncomputable def c271trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300e3c03b3ff2c3fc83ff20c03b03f20cfc8fcf20f3cb3cf2ff3cb33f2
noncomputable def c271trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0fcf03f300cc303f0c0cc003f000cfc0e0f03b3c0eff038cc03
noncomputable def c271trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c271trrrl c271trrrr
noncomputable def c271trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c271trrl c271trrr
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c271t⟩
theorem c271tllll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tllll.values = true := by
  decide +kernel
theorem c271tlllr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlllr.values = true := by
  decide +kernel
theorem c271tlll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64560) c271tllll c271tlllr (by decide +kernel) c271tllll_closed c271tlllr_closed
theorem c271tllrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tllrl.values = true := by
  decide +kernel
theorem c271tllrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tllrr.values = true := by
  decide +kernel
theorem c271tllr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c271tllrl c271tllrr (by decide +kernel) c271tllrl_closed c271tllrr_closed
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c271tlll c271tllr (by decide +kernel) c271tlll_closed c271tllr_closed
theorem c271tlrll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrll.values = true := by
  decide +kernel
theorem c271tlrlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrlr.values = true := by
  decide +kernel
theorem c271tlrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c271tlrll c271tlrlr (by decide +kernel) c271tlrll_closed c271tlrlr_closed
theorem c271tlrrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrrl.values = true := by
  decide +kernel
theorem c271tlrrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrrr.values = true := by
  decide +kernel
theorem c271tlrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c271tlrrl c271tlrrr (by decide +kernel) c271tlrrl_closed c271tlrrr_closed
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c271tlrl c271tlrr (by decide +kernel) c271tlrl_closed c271tlrr_closed
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trlll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trlll.values = true := by
  decide +kernel
theorem c271trllr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trllr.values = true := by
  decide +kernel
theorem c271trll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c271trlll c271trllr (by decide +kernel) c271trlll_closed c271trllr_closed
theorem c271trlrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trlrl.values = true := by
  decide +kernel
theorem c271trlrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trlrr.values = true := by
  decide +kernel
theorem c271trlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c271trlrl c271trlrr (by decide +kernel) c271trlrl_closed c271trlrr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c271trll c271trlr (by decide +kernel) c271trll_closed c271trlr_closed
theorem c271trrll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrll.values = true := by
  decide +kernel
theorem c271trrlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrlr.values = true := by
  decide +kernel
theorem c271trrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c271trrll c271trrlr (by decide +kernel) c271trrll_closed c271trrlr_closed
theorem c271trrrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrrl.values = true := by
  decide +kernel
theorem c271trrrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrrr.values = true := by
  decide +kernel
theorem c271trrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c271trrrl c271trrrr (by decide +kernel) c271trrrl_closed c271trrrr_closed
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c271trrl c271trrr (by decide +kernel) c271trrl_closed c271trrr_closed
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 206621377
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0ef038cf203370cd00cbcf2
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 206621457
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16ae9ce76005ace739d8016b69da700b9ada0e9d8016b074e76005a80769c0016ae9da701883800018000000000601653800018066ea000163005ace769c0
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a76815aaca000ec740004ed0815dd5601da0540004e768150000000ca040005a10281016a3b4e76005aced39d8dd560000a040004ed0281
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24388254168) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ced3b55000ae9da194002ce73b55000b69ced540028ed3b552b37683ad5405cc1d3b55015801db6859ba8ed072d000aeb432c4002ba73b55
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xacd8003ada0158000100c002ba76ac2000b39dab08002da76ac2000a3b42b08002ced0ac2aaca0000e08ac40000382000a000183805cc1d6ac2
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23154485357) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739808131869) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb4ed39d9d3b41d600ed3b4c769da739ce6e9ce0e9ced01da168380018000), (unpackWindows 9 3 5 0x159b0172cdd40566eab2b1155940028000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24388254168) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23154485357) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739808131869) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 206621477
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16ae9ce76005ada769c02e6a3b3a76005ad9d39d866ea000163005aba769c0000000006018838000180aace000060005ace769c0
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd56000ec740004e76815000169da054ac40003b1d00016840a040004ed0281016b69ce76005aced39d80000000ca040004ed0815
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375671256) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x159675a1b4002da73b55000b3b4ed54002ba768650173674ed54002ba73b5566ea01d9cb4002bad0cb12b363b3ad54002ce73b55
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560000403000b39dab08002da76ac22b36000eb6805cd9d6ac2dd560000e08002800060e000b3b42b08002ba76ac2
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739808117634) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085936033) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b4e7674ed675803b4ed3b4e739cdd39d9d39da03b380018000), (unpackWindows 8 3 5 0x2b3602e59ba80acdd5656200028000), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375671256) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739808117634) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085936033) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 206621497
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f0f3331
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ec00ccf2c334032c0cbcf2
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 2766629217
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff000c4cf000c0c30f0c3cf0
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcb3cd3f34ccd00340cdc3343cd
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc38c0e0c38f3230c8332ccc800e
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c30f38003c00c3c3
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 4046629217
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323f340320f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0f003030c00f0f3b30e0338c0e3cc800e0c38003
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 5326629217
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323f340320f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0f003030c00f0f3b30e0338c0e3cc800e0c38003
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 7886629217
noncomputable def c279tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00f30c3cc00330000c300300c0c30330
noncomputable def c279tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c4fff0003c43ff00cfc333f03cfc33ff0
noncomputable def c279tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c279tlll c279tllr
noncomputable def c279tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3400cd033c70cf1333c700cd
noncomputable def c279tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccb003200ccb3fcdc3f34cfcd0ff340032
noncomputable def c279tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c279tlrl c279tlrr
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c279tll c279tlr
noncomputable def c279trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b000e0c0383f3203ccb0f3233ccb3f32
noncomputable def c279trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033b3f0e00338cf0eccc380f0ec3c383f0e
noncomputable def c279trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c279trll c279trlr
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c00cf00f3ccfc303f0f0fc30003f03c33030c03c30000f03ce03f3b0fce3000cc3c3
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x330ccc00), c279t⟩
theorem c279tlll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlll.values = true := by
  decide +kernel
theorem c279tllr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tllr.values = true := by
  decide +kernel
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c279tlll c279tllr (by decide +kernel) c279tlll_closed c279tllr_closed
theorem c279tlrl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlrl.values = true := by
  decide +kernel
theorem c279tlrr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlrr.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c279tlrl c279tlrr (by decide +kernel) c279tlrl_closed c279tlrr_closed
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trll.values = true := by
  decide +kernel
theorem c279trlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trlr.values = true := by
  decide +kernel
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c279trll c279trlr (by decide +kernel) c279trll_closed c279trlr_closed
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 10446629217
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30323f340320f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf030c003c00c3c3033830ecc3800eccc8f3230383ce
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 15566629217
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff030c40f133c3cf000c0c30f0c0ff0
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8fcdff34032f3343cd03370cd33373cd
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3830ecc38f0e003b00eccc8f32fcc8c0e
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c300fc0ff030f0c30f38003c00c3c3
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 16846629217
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13fc3ff003c4cf000c0c30f0c3cf0
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200c8c320ccb3cdc334ccd0f34fcd
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333383ce3f3b30e0038c0e0c380ce
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f030c3c300fc0ff
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 18126629217
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f340f1c3c40cdf3c0ff000c0c3033c3ff0
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038f32fcc800ec0c83323f37fcd00cb332
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f003300fc0303383cecc38f0efc38003
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ffcf0c03f30fccff
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 20686629217
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cfc0ff0ffc0cf0f3c00f000c0c30c3c03f0
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb3323f37fcd00cb0cd0f37ff1cfc4ff103373cd
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38fce0338ccef33b30e3c38c0efcc800e0c3bf0e
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fc3c3cf0c0c3000f003c30c03f
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 21966629217
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c3c4cf1f3c4ff0ffc0cf000c0c30f3c00f1
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3200c8332cccb3cd3f370cdffc40cd0f37fcd
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfce333bcce0f38f0efc3830e303bc0ecc380ce
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0f0f3c3c00c0c3c30c03f
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 24526629217
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc80320ccb3cdc3343cd3f370f1ffc00f1f3c003030c0cf03fc00cd
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f0c0c3c30f3c3000c0ce0f3830e0038c0ecc3b003
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 206637237
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cd30300f100c303030c30f1
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0fc0e03cb0f2303b003
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 206637277
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0cc0e03cb0f2c00c03203370cd03c403030c0c0cc3c7032
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 206637297
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30330380f2c3cb003c3370f10334c0c00c0c3003c4032
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 206637337
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f10c3c730f1303c400f1c03c7c0f1c0030303000030c030000c30030f00c0300c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c303c0c0cc303f000ff00e3000c0303cc03b00f20c03b00320033700cd003c8f00e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 206637357
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d03370cd03c70f100c0c30303000d
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c00303cb0f2303b003
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 206637377
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203370cd00c80f100c0c3030330f1
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c003003b00e303b003
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 206637497
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80f100c0c3030f30f1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc03c3c8c0ec00c303
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 206637557
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30330380f2c3cb003c3370f10334c3c00c0c3003c4032
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 24526677217
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec3380320038c0ec3c40fd00c0c3003c70fd
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0ff0f0f3c3c00c0c3c30cfc3
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
