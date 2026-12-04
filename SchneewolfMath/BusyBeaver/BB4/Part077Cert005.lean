import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part077
noncomputable def c352M : Machine 4 := unpackMachine4 766751527
noncomputable def c352tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb267bdef6d0003efb583872665def6d2c99977bdb47267bdef6d000b6f7daa4726602ef6d0000177da9c000000004000006fb510001ddbdf6a92c9980bbdb4
noncomputable def c352tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe0009c54003f6a271500000008a0400076a22810001dac0a040006fb585801e60017790ee4ef7becc3b925defb30164977becc0593bdefb30ee48000281
noncomputable def c352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940293836) c352tll c352tlr
noncomputable def c352trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1dc00172980776fb54c200015814e08077000048a01ddbed5228164ef7d55500000114e08164977d5550001dac2c74ee4977d5553b93bdf55540005445382
noncomputable def c352trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x164ef6d9ab000e02e66ecee4976d9ab05925db66acee4ef6d9abb2545dedbd9c956f7b6f6725402edbdac9500bb6f672545dedbdac956f7b6f6
noncomputable def c352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3069924546) c352trl c352trr
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063978773) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdf4bbeef7b2ef602ef7daf6b0000bda880010000), (unpackWindows 6 3 5 0xb00ee059277240038000), c352t⟩
theorem c352tll_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tll.values = true := by
  decide +kernel
theorem c352tlr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tlr.values = true := by
  decide +kernel
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940293836) c352tll c352tlr (by decide +kernel) c352tll_closed c352tlr_closed
theorem c352trl_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trl.values = true := by
  decide +kernel
theorem c352trr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352trr.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 2) c352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3069924546) c352trl c352trr (by decide +kernel) c352trl_closed c352trr_closed
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 2) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063978773) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 766751547
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f34c0df0343cd00c70310000cfcf3f0c31
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcf0fe0fcf3f333cbcf2c0c80f2c3c80fe
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 830751207
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c8ccdf33703230c4c0d0000031c0c7c0d
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3f8cf3f3cb03e03fbcf3
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1086751227
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f833f30c034c032003c80fcc000c400cc00000000c00f333031
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1086751247
noncomputable def c356tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x228100017488a04077173365001dd1ccd940ee5800028101dc5cce8b00774733a2c0000000040000046e910000005bce8700001733650
noncomputable def c356tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ba8c8e7534ee580b9d4d3ba802e7534ee5b239d4d3b96c8df494003e66c8b9000e0009c54003dd22715000f99b1c5400a00b7d4d
noncomputable def c356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107397761) c356tll c356tlr
noncomputable def c356trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72f5364737807717335b201dd1ccd6c814d0005cde01dd1ba56280004d91b9e00009114e080004d8538201dc00016280770005bae
noncomputable def c356trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ba8c8e67ac00a00b99eb3ba802e67acee5b2399eb0000c8dd20c00380b79bb75340017399cbd4d91ce675353647398ee580b99eb
noncomputable def c356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1974879673574) c356trl c356trr
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x32390172c8dc05bc7332e67364733646e9000b74880010000), (unpackWindows 6 3 5 0xeea001401dc772c0038000), c356t⟩
theorem c356tll_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tll.values = true := by
  decide +kernel
theorem c356tlr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tlr.values = true := by
  decide +kernel
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107397761) c356tll c356tlr (by decide +kernel) c356tll_closed c356tlr_closed
theorem c356trl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trl.values = true := by
  decide +kernel
theorem c356trr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356trr.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1974879673574) c356trl c356trr (by decide +kernel) c356trl_closed c356trr_closed
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1086751267
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3f5626150001d5b8a04003800261500000008a0400067ab7503b120000a04000756228100299cc649000a5f3192401d99cc649000016f191c000000004000005fab10001d97cc6490003e7ab730
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d99ead2280760005ba601d800012280002c453820000b714e080765fab48a05139cf74b4144df3dd2d3b139cf74b414496fdd2d0001d5ba874ec496fdd2d3b137cf74b40000045382
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1062659605) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x189d5f39cf662745be73da89d16f9cf6627402df3d8ec96739ec605259ce7b1a89d00b7cf63b257ce7b18ec916f9ec605245be7b1800a67ab4ba00297ead2e807667ab4ba002402dfb181495f39ec6
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b139ce63ac144e7398eb3b137ce63acec496f98eb05125be63ac144df398eb01d99cf572c0765f3d5cb00297cf572c00380b78b362759ce73da89d6739cf600005bf572c00a673d5cb
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2791023287542) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31775700154) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x339edf3d2dfb9ce6f9c96f9016fd5bb3d5dfab000bd5880010000), (unpackWindows 6 3 5 0xa00ec051276240038000), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1062659605) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2791023287542) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31775700154) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 1086751327
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc73c31cfcc733f1000c73031000000f0003f300c31
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccccfe33ff833f333cc800f20f034c032330c8c0fe
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 1086751347
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3133f300031cc0c4c3cc000000fc000f300fcc
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf2ccf373fcd300cb30cdcfcc4300d0fc373ccd
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16177) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffe033f8ccfe30ff8cf3e30fc8cff2300f8c0fe
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffcf33f30ffcc03f3cc3cc3cf3cf3cc33f3
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16177) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 1086751387
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc4300d33f300031cc0c403cc30f300ccc000000cc0333300fcc
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf2303cb33cdcff34c032cfc3730cd0cc37330d0fc373ccd
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc3333333f8c3fe33ff8c33e33cf8cff2333c8c3f2300f8c0fe
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcf3cf30cfcf33f30c3cf30f303ccc3f33cfccc3cf3
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 1086751427
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff3fffcfcff00ffc0fff3f0fc0cff3f03c00003f0003c3f0f3fc
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3303fbc0fe0cfccc032f00c8f00dcc0c4300dfc03400f2
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 1086751447
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccc032003c8c0fecc0c4300d000000ffc000c433cd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 1086751527
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a040004662281000f98cdcc000066337503b120000a0400a5f319a401d99cc669000016f199c000000004000005e3310001d97cc669000a67319a4
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x144e73154d00000114e08ec4df3154d05137cc5534ec4e73154d000119ba874ec496f154d000e0009854003c662615000f19b985414496f154d
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73851521) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa25402df31989516f9cc601d998cd2e800a66334ba625402df3180760005ba601d978cd2e80765e3348a00013714e08076000048a01d998cd22800a5e334ba
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x144e7398ab000e02de2ccec4df398ab05137ce62acec4e7398aba2559ce7318ec496f98ab62557ce731a8955f39cc662559ce731814496f98ab
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2788800044230) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79975298) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x339cdf392df202df319de33ce637cc4b78c66e000b19880010000), (unpackWindows 6 3 5 0xa00ec051276240038000), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73851521) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2788800044230) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79975298) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 1086751547
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcccffe0cfccc0fe003c80ff230ff83fcd0c03433cdcc0c4000003ff0003103fc4c032
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 1086751567
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff333ff833f3303f800f203fc8c3fe0ff34300d0cf340031000000ffccc0c4c032
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 1086751587
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc032ccf373fcd0fc340f310c03730cd000c40ffc33ff003fc000000fc030ff33031
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff3ccfcf30f30cfcc0ff333ff8c0fe30ff8cff2033c8c3f2300f830f3
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 1150751207
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320cf340fcd0ff340ff1000000031cc0c4300d
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff333ff833f303fccc3fe03fc8c0fe00ff80ffe
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 1214751207
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc33f303fcc0ffe303f8c3fe33ff800f20ff34c0320c0340000000c730310cf340ff2
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 8958751207
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0373f31ccfc73ff1cc0c40c31000000f00000c73c31
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3ccffe0cfcc3ff3003c8c0fe300c8cc3233cc8ccfe
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 2) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 2) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 21758751207
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xefab14540003eac81d0000fab0a040038002515000efa89454ea4800028100000008a04003ddf5628000000004000004df5100000177d59000003ea2281
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x754df548a01d577d5228000544538200015614e08075000048a3a937bbf154104deefc55041259bf154ea4ceefc5504133bbf1540000045382
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1006253833301) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x52717bdeefa09c5ef7bbe827059deef949c4ef7bbe82713bdeef949c00b3bbe827002ceef80755df54b201d537d52c80084df54b2002177d52c949c1677bbe
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xea4def77e304137bddf8c10496777e33a933bddf8c104cef77e300217bbea9c00380b37ab01d53bbea9c0084eefaa701d57bbea9cea496777e3
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23526047) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31406971302) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f7bcef72cef77d66fa80b3bddf3bbcb37beac000afa880010000), (unpackWindows 6 3 5 0x800ea041275240038000), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1006253833301) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23526047) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31406971302) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 65959207
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f0f233cbcf23037c0d0000031c0c40f2
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 197159527
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30331c00c4303100cc4003c0000000c0c03000031
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c8f30dfcc34330df0cc4300dcc037330d
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c8ccf2f33c80cf2c03c8c0f2f03cb0cf2
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030cc0033030c00ce3f3cbfcf2c003b00ce
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 213159207
noncomputable def c373tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18a3800028101d947c28a153651f0a28620e0000a0407600b0a280000000040000051f010054d802c288153600b0a28
noncomputable def c373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18a9961463d62a65851ec4003be147b162a6f851ec4003be026150000f808a058a98000615000e000985400396147b1
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c373tll c373tlr
noncomputable def c373trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26c500059c23b14001607a6c5000581e00010a3e07800040453829b100000e08ec5000038200000114e0a6c4000581e
noncomputable def c373trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54d947c154c07651f050b54d802c154d53600004039b150a3e708ec5428f84e9b150a3e138076000050b
noncomputable def c373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015024253378) c373trl c373trr
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694832346685) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e142c2947c0058428f000af8080010000), (unpackWindows 8 3 5 0x62a6a9b00764d8a3b1536200038000), c373t⟩
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tll.values = true := by
  decide +kernel
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlr.values = true := by
  decide +kernel
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373trl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trl.values = true := by
  decide +kernel
theorem c373trr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trr.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015024253378) c373trl c373trr (by decide +kernel) c373trl_closed c373trr_closed
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694832346685) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 216359207
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc40331c0cc4c331300c7c031000000031c00c43031
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03cbf30dc00c800f20cc37330dcc034f00dfc034f30d
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cb0cf2333cbccf23c3cbf0f2f03c830f2cc3c80cf2
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0c33000fc0033030c00ce3f3cbfcf2c003b00ce
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 2) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 2) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 222759207
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2f03403203c8c310000031c0c4c0d
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0f003f3c80cec338303
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 229159527
noncomputable def c376tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc0f3f000fc03cf03f3c0c3f03c3c00cf0303c00000003c030f0333c0
noncomputable def c376tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f00cfcffcf000fcc03f03f3ccfcf3ffc0cff00ffc00c0f0ff3c
noncomputable def c376tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16320) c376tlll c376tllr
noncomputable def c376tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fc3cff3c3fcc0ff0c3fc0cff0fcfcff3f03cfc333f3ccfccf3f003fc
noncomputable def c376tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c40f31ffff00031c00c43ffccfff0cffc03ff30ffcf3ff0fffc
noncomputable def c376tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c376tlrl c376tlrr
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199932) c376tll c376tlr
noncomputable def c376trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf0d0fc370f0dcc0340f0d33c34ff31ffcc43f3133cc7cf31cfcc4300d
noncomputable def c376trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf33c83cf2033cb0cf2333cb00f2303cb00323fc37ff0d003cbc0f2
noncomputable def c376trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c376trll c376trlr
noncomputable def c376trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3fbfcfef33f83cfecf3f80cfec33f800fe3f3cbfcf2c03f8ccfe
noncomputable def c376trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f0fcfc3f0f0c0fc3c3f0c03c3c0f0f0ffec0ff80ffe3000cc3c3
noncomputable def c376trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c376trrl c376trrr
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c376t⟩
theorem c376tlll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlll.values = true := by
  decide +kernel
theorem c376tllr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tllr.values = true := by
  decide +kernel
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16320) c376tlll c376tllr (by decide +kernel) c376tlll_closed c376tllr_closed
theorem c376tlrl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlrl.values = true := by
  decide +kernel
theorem c376tlrr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlrr.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c376tlrl c376tlrr (by decide +kernel) c376tlrl_closed c376tlrr_closed
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199932) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trll.values = true := by
  decide +kernel
theorem c376trlr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trlr.values = true := by
  decide +kernel
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c376trll c376trlr (by decide +kernel) c376trll_closed c376trlr_closed
theorem c376trrl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trrl.values = true := by
  decide +kernel
theorem c376trrr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trrr.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c376trrl c376trrr (by decide +kernel) c376trrl_closed c376trrr_closed
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 245159207
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe57c9aa400035e2281000e0009454003b5e251501d526c648148380002810000000040000049af10001d402be4800000002281
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d526bd02cea43e4d8be3a9119362f8075000040b3a900015e780003e4d79e3a900000e0800000453820000f114e08000464d79e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996353705) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd8c8af949b1935e02be326be4d000ad7880010000), (unpackWindows 4 3 5 0x1d475200038000), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996353705) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 1531559207
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf33403230c4c0d0000031c0c7c0d
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c0fec3fb003cfc8ff233cbcf20fcbff2
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 14331559207
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3340323037c0d3334c3100340310000c00c0c700d
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f03f03fb0fe000f3f23fcbcf2c3c8cf20fcbff2
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 254759207
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2f03403203c8c310000031c0c4c0d
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3c33f0f003f3c80fec3f83c3
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 385959207
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0f2000c00d0000c0000c4c0d
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 453159527
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30303c8c0d3c340ce0cc403130c403c00000c00cf0f31
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 453159587
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c30338f0d03cb0033cc4c310cc433c000003c00c4c0d
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 469159207
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c303c80cec00cf313034031000030030c4f0d
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 472359207
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c303c80cec00cf313034c3100000310cc4f0d
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 478759207
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c3033b0030c0cc0d3c34c3100000313cc40f2
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 485159527
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c4f3c00003c030f00fc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30c0fe3034f0d03cb003
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 501159207
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f3c3c00c0f203fb30330343313cc403100003c030c4f0d
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 510759207
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f3c3cc0c0fec00f0c33c34f313034c3100000310cc40f2
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 517159527
noncomputable def c390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f333c03f0fc00000cc00f0303c
noncomputable def c390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf1f3c4331cff0031f0c7f31
noncomputable def c390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c390tll c390tlr
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f3033f3b003030ccce3cc80f230c8c0d0c34f0d0cc83ce
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tll_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tll.values = true := by
  decide +kernel
theorem c390tlr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tlr.values = true := by
  decide +kernel
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c390tll c390tlr (by decide +kernel) c390tll_closed c390tlr_closed
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 517159587
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1ffc433100c7c31fcc733cc3f03c000000c0c0f33fc
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0f0c3c00f303330c30e3338f323c34c3203c8fce
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 533159227
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4331fcc7cf10c3003100000c00f03c31
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c303c8cce3c34c323cc8fce
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 533159267
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c80f2333bc31000030c00c4c0d
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 533159287
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0df3c4ff1ffc7c31fcc430c000030000c4cf1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3c3cc0c0c3c30c3ce3f380f20cc8f32333b003
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 533159327
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0df3c7ff13037c31000030c00c7f31
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cfce3cc80f2333b003
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 533159347
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0df3c7ff13037c31000030c00c7f31
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cfce3cc80f2333b003
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 533159367
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13034f31fcc7cf100c4c3100003000c33c31
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0cfcec00f30303c80ce00c8c323cc8cce
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 533159387
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0dfcc7cf1ffc4c31f0c430c000030000c4f31
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0c003c00f3030338cce30c8f3203c8fce
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 533159427
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303430d3fc4cf1f3c7ff1f0c433c00c4cc000003003f03f31
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c3c00f303c30ccce0f38f3230c833203c8fce
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 533159447
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff13034cf1f3c4ff100c7c3100003000cf3f31
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c333383ce30c8f3203c8fce
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 533159467
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cccef338cf2f0c80f2f3cbc0df0c4c0dfcf00000cf0f3c00c4c32
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 533159487
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbff13034f0df0c7f31000033c00c7cf1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c3330f3c33f3b00303c830e333b303
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 533159527
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037f31f3c7ff100c7c3100000c00cf0331
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00f303c30ccce30c8f3203c8fce
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 533159567
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0df3c7ff13037c31000033c00c7f31
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f303c30cfce3cc80f2333b003
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 1) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 533159587
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3034f0df3c4ff1ffc7c31fcc433c000030000c4cf1
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0f003cc0c0c333383ce0cc8f3203c8fce
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 536359207
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d3fc7ff13037f3133c7c3100000310cc7cf1
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3c3cc0c0c3c30c3ce3f380f20cc8f32333b003
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1822759207
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037f31f3c7ff100c7c3100000c00f00331
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f303c30f3c33338fce30c8f3203cb003
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 8222759207
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32ffc4c0d3c37f310000031f0c7cf1
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f0c3cf0f00303c8cce3f3b303
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 21022759207
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37cf1ffc4c0df0c433100000c000c7f31
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc0f0c3cf0cfce3cc80f2333b003
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 549159527
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x331fcc40313ff3ffcf0c4cfcf3f3c3c00003c0fcf03fc
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f3c33ffb003cc0cf3203c8f0dffc4c0d30c8cfe
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 565159227
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfec00cc0d30c80f20f30031000000c0333c31
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 565159267
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0d3c37f31f3c7ff100c7c3100003c00f30331
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f003cc0f0c333f83fe3cc80f203f8ffe
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 565159327
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfcc7cf1ffc403100003000f33c31
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00f303c30ccfe30c8f3203c8ffe
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 565159347
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dfcc7cf1ffc7c3100003cc00c4331
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00f303c30ccfe30c8f3203c8ffe
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 565159367
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d33c7cf13fc7c310cc43cc00003c000c7f31
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3cf0cffec00f30303c8cfe30c83323cc83fe
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 565159387
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d3cc7f31f3c4c31f0c43cc00003c000c4331
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30f3c3c00c303cc0c0fe33f8f3200c8c3203c8ffe
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 565159427
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x310ff0ffcfff0cfc0003c00f0f3cfc
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00ccfef3fbc323037c0d30c80f2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 565159467
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300330c80f233fbc3100003fc00c4c0d
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 565159527
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037f31f3c7ff100c7c3100003c00ff0331
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3c00f303c30ccfe30c8f3203c8ffe
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 565159587
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d33c7cf13fc7c310cc43fc00003c000c7f31
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3c3c00f303c30ccfe0ff8f3230c833203c8ffe
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 8254759207
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0df3c7ff13037c31000030000c7f31
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcc0f0c3cf0cffe3cc80f233fb003
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 21054759207
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c37cf1ffc4c0df0c433100003c000c7f31
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcc0f0c3cf0cffe3cc80f233fb003
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 1857959207
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc03303400000c40f2
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 4437159207
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8ff13034f0d30c4f31000030000c4cf1
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03c30f3c3c00cc0303c80ce0f3b303
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 4469159207
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d00c8cf13fc4c0d30c433100003c000c4f31
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03c30f3c3c00cc0303c80fe0ffb303
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 8257959207
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc03303400000c40f2
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 9537959207
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc00cc03303400000c40f2
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 10837159207
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf03c30cc03033b003cc0c0323034f0d30c40000c000313cc40f2
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 10869159207
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323cc4c0d3c34c3100003c000c4331
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3cf0f30303fb003300cf03
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 15957159207
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0f0c3300c0cec00f3033c34f313034031000030030c40f2
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 15989159207
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34f313034c3100003c000c4331
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3cf0f30303fb003300cf03
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 21057959207
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c300ff303c00cc033c0cc0d3c3403100000c00cc40f2
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 22357159207
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c83f23c34ccd3f34cf13fc4031000030003c4c0d
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 22389159207
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340f23034f0d33340f133c403100003c00cc4ff1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccfcf03c30cc030ffb003cc0f3c3
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 23617959207
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3fc00cc03303400000c40f2
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 773159527
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc73331000c7303100cc7003c00cf00cc000000c0c033303033c
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f3333cc0cce33338c033003c80cf2cc034330dccc34c0ce
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 789159207
noncomputable def c437tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c73031030c43f0000000330003c000031
noncomputable def c437tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc433f1ccfc43cf1cfcc430f1cc3c73cf1
noncomputable def c437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209713) c437tll c437tlr
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cccc33303ccccc3333f38c03300cccc3ce3333803ce003c8300d030343c0d303380fce
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c437t⟩
theorem c437tll_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tll.values = true := by
  decide +kernel
theorem c437tlr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tlr.values = true := by
  decide +kernel
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209713) c437tll c437tlr (by decide +kernel) c437tll_closed c437tlr_closed
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 792359207
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330dcccc4300dcc0340331000000031cc0c43331
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccc033303cc0cce003c80cf230338ccce
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 2) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 2) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part077
