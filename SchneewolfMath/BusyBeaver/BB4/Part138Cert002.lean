import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c60M : Machine 4 := unpackMachine4 88691277
noncomputable def c60tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54f437bdfc153d3def7f054f4000dfc0ff865fccd83fe1ccf336153d006f7f03fe037f336007872d450c3fe001f336000072d418000000000601474000018001e00001430ff83dfccd8
noncomputable def c60tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7fbf99e4101ff9e679040783f96629828e000f8840780f9662901fe3e67904000000320100016a0c80553d3f997f054f5ccbdfc153d0f997f054f59e65fc00006796a1d
noncomputable def c60tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1459590461424) c60tll c60tlr
noncomputable def c60trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf0565fcb4e3c143e5a748f050dfcb4e3c1401f2c78003f2ccfc23c14f7f2d38f05000038200000190e0a0a9e5efe6982a637bf9a60a9bdefe6982a7ccbf9a40005064382
noncomputable def c60trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20a9e5fcd5b82a7ccf356e0a98dfcd5b01ff9e5a0ce0a9807cd5b82a6f7f356c003da8381301fe3e5a0ce0a380004033c159e5a748003f33cb7e000e000e04c07fbf96833
noncomputable def c60tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032201005522) c60trl c60trr
noncomputable def c60t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244523523689) c60tl c60tr
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xe67997f1efe0dfc00f99e65fcc8f99cf2cfe587cb72d4e65f97bdef78def00df6a0c0018000), (unpackWindows 7 3 5 0x3fe0a980f03c15051c0038000), c60t⟩
theorem c60tll_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tll.values = true := by
  decide +kernel
theorem c60tlr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tlr.values = true := by
  decide +kernel
theorem c60tl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1459590461424) c60tll c60tlr (by decide +kernel) c60tll_closed c60tlr_closed
theorem c60trl_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trl.values = true := by
  decide +kernel
theorem c60trr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60trr.values = true := by
  decide +kernel
theorem c60tr_closed : every (GhostNGram.checkLocal c60M c60S 2) c60tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032201005522) c60trl c60trr (by decide +kernel) c60trl_closed c60trr_closed
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 2) c60t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244523523689) c60tl c60tr (by decide +kernel) c60tl_closed c60tr_closed
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 88699277
noncomputable def c61tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfb75238bd001dd8be2f400770078bd03edc01e2f400775238bd001dc3c5232007747148c800000000601474000018001dc00014300775f148c8
noncomputable def c61tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f63c5f0e40770f14629000f8a470e40038f17c3900017c508040005f1491d0000000c804000629220100011c50805ca38003c21
noncomputable def c61tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1080019618768) c61tll c61tlr
noncomputable def c61trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x18be287800062843823b9401e28780005238a1e3b940000e08000006438201f71c5f0e4003df17c3901f77c5f0e40005244382
noncomputable def c61trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f77c51ccc003df1471301f63c51ccc07dc714733000f8a49c4c0038f14713000f8be29b9ca38000403000e000dc4c003c714713
noncomputable def c61tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042861498) c61trl c61trr
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014070329) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x62f8a47001e2f8bc7171e2f7c5238a0f14c5258a440018000), (unpackWindows 6 3 5 0x7d80ee3b94e51c0038000), c61t⟩
theorem c61tll_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tll.values = true := by
  decide +kernel
theorem c61tlr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tlr.values = true := by
  decide +kernel
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1080019618768) c61tll c61tlr (by decide +kernel) c61tll_closed c61tlr_closed
theorem c61trl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trl.values = true := by
  decide +kernel
theorem c61trr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61trr.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042861498) c61trl c61trr (by decide +kernel) c61trl_closed c61trr_closed
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014070329) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 88707277
noncomputable def c62tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7862f8bd001e001e2f4007762f8bd03edd8be2f400770078bd000000000601474000018001dc0001430fb70078bd0
noncomputable def c62tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f77c5f0e407d8f17c39000f7c5f0e40770f1462900017c508040005f1491d728e000f0840038f17c39
noncomputable def c62tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c62tll c62tlr
noncomputable def c62trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf8a336e8ee50078a1e00018be28780006284382000f7c5f104ee5000038200000190e080006292382
noncomputable def c62trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf7c5212c07ddf14733000e3c5212c003df14713728e000100c0038003713000e3c51c4c07d8f14733
noncomputable def c62tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1043303022) c62trl c62trr
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955350081) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xc5f001e2f8b8f17be283c500018000), (unpackWindows 6 3 5 0x7d80ee3b94e51c0038000), c62t⟩
theorem c62tll_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tll.values = true := by
  decide +kernel
theorem c62tlr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tlr.values = true := by
  decide +kernel
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c62tll c62tlr (by decide +kernel) c62tll_closed c62tlr_closed
theorem c62trl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trl.values = true := by
  decide +kernel
theorem c62trr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62trr.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1043303022) c62trl c62trr (by decide +kernel) c62trl_closed c62trr_closed
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955350081) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 88739277
noncomputable def c63tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f5dabeaf4007762fabd03f5d8beaf400776afabd001dd7d62f00077007abd000000000601474000018001dc0001430fd7007abd0
noncomputable def c63tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3df57d39000fac5f4e40038f57d3901fa3d5f4e5ca38003d210001ac408040005f5420100017d526740770f54629
noncomputable def c63tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c63tll c63tlr
noncomputable def c63trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6afaa1e0001aa10e08ee5007aa1e00018bea878000006438200278beb144009eafac513b940000e080006204382
noncomputable def c63trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7edf54733000e3d51c4c003df5471301fa3d51ccc003800371300017d62138003eafaa76728e000100c003eb10713
noncomputable def c63tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1051250362) c63trl c63trr
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34057059641) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xd5f58be803d5f58beae3d5f58bdf541ea9ac400018000), (unpackWindows 6 3 5 0x7e80ee3b94e51c0038000), c63t⟩
theorem c63tll_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tll.values = true := by
  decide +kernel
theorem c63tlr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tlr.values = true := by
  decide +kernel
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c63tll c63tlr (by decide +kernel) c63tll_closed c63tlr_closed
theorem c63trl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trl.values = true := by
  decide +kernel
theorem c63trr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63trr.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1051250362) c63trl c63trr (by decide +kernel) c63trl_closed c63trr_closed
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34057059641) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 88755277
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x574fe65fc0078733ccd83fe1ccf336015d0f997f001e197f3320078007ccd800000000601474000018001e00001430ff8007ccd8
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3bf99e4101e03e598a40038f99e4101fe3e679040006796a9d0000000c8040003f9220100019e588060a38003e21
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93792606192) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f2ccfc20001cb10e08f05007cb1e0001ccf2c78000006438201ff9e6790400af32fe693c140000e080007244382
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaf33cd5b000f9e5a04c07f8f9683301ff9e5a0cc003bf92813000fccf2dfa0a38000403000e000e04c0038f96813
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 106940758) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1048157761) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xe67997f003e67997f323e673cb0f967f25ccbc0018000), (unpackWindows 7 3 5 0x3fc00a80f03c15051c0038000), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93792606192) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 106940758) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1048157761) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 88771277
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3edc01e2f40fb70f14bc03edd7c52f00077000050c00000000601474000018000018a4c600077629350c
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f78a5f0e4077629062901dc3c518a40005f1499d3edd8be2f4000000032010001498c805ca38003c21
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1080002841552) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b943c52138003d20cdba000f8a336e80004c6438201f77c5f0e4ee5000038200000190e08ee50078a1e
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f77c51ccc07de29073301f63c51ccc0038003713000f4be29b8003e2f8a6e728e000100c003d263713
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023644092494) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33704475705) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x62f8a5f001e2f8b8f17c52f7c5078a6293c521498c0018000), (unpackWindows 6 3 5 0x7d80ee3b94e51c0038000), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1080002841552) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023644092494) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33704475705) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 91843277
noncomputable def c66tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7b3def7e03eecf7bdf8007b0def7e001ec01bdf80fbb006f7e03eec37bdf8007b3df8ac801ed57e2b20078000050c00000000601474000018001ec37e2b220db00037e0
noncomputable def c66tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3d5efc5901f757bf164003bdefc59000e37bf16407d8defc5901f6f7bf1640000003201828e000f084fbb62af7e03eed57bdf8007b62af7e001ecfc55f80f06806fc59
noncomputable def c66tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33107671008) c66tll c66tlr
noncomputable def c66trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x780f126aa01e037e24d800055f891e3c1401e24780003df891e00018ae24780003f1238200015c48e080000064382000efc57164f05000038200018948e080003f1291e
noncomputable def c66trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1f757e2d2c003e2b8b4b000ef7e2d2c07dbdf8b4b000f57e2d2cf068078b4b000e37e2d2c0038003813000ef7e25ba0a38000403000efc4ad2c07d8df8b4b
noncomputable def c66tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005661634) c66trl c66trr
noncomputable def c66t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1043004505) c66tl c66tr
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x315c55f87bf037e003c3f157e258abeaf7bdef1bde01bc0018000), (unpackWindows 7 3 5 0x3ec0781e0d3c15051c0038000), c66t⟩
theorem c66tll_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tll.values = true := by
  decide +kernel
theorem c66tlr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tlr.values = true := by
  decide +kernel
theorem c66tl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33107671008) c66tll c66tlr (by decide +kernel) c66tll_closed c66tlr_closed
theorem c66trl_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trl.values = true := by
  decide +kernel
theorem c66trr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66trr.values = true := by
  decide +kernel
theorem c66tr_closed : every (GhostNGram.checkLocal c66M c66S 2) c66tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005661634) c66trl c66trr (by decide +kernel) c66trl_closed c66trr_closed
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 2) c66t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1043004505) c66tl c66tr (by decide +kernel) c66tl_closed c66tr_closed
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 7775043277
noncomputable def c67tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x50a4000dc6d80f50a0003164c7d428000c593001d400000a0c0000000000c00a1c8000003005a12000000c00750a0003164c
noncomputable def c67tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x50a1c00037085f7d400370a6c000000003100477d400370a6c3d44000dc6d81f51000371b6050f5000dc29b0f7d400370a6c
noncomputable def c67tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128711583538016) c67tlll c67tllr
noncomputable def c67tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1df51c6dc3ca801d471b70f2a50f51c6dc3ca8f50a0037181e0000000c41c08750a0037181e7d42800dc6079f7d40dc6dc411df50371b7104f7d40dc6dc4100750371b7104750a0dc6dc413d428371b7105f50a0dc6dc4150f50371b7104750a00000702
noncomputable def c67tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 182110908374049) c67tll c67tlr
noncomputable def c67trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x50f7dc6dc7d49f50f71b71f520077dc6dc7d48750f71b71f527df51c6dc3ca94296000021320001dc6dc7d48f50f71b71f52
noncomputable def c67trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x50a4c0000303d428700000803296840000200df50a0000d3723df7dc6dc7d49f7df71b71f523d42800034dc9429600371886
noncomputable def c67trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 131801569238866) c67trll c67trlr
noncomputable def c67trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x7df7c371b51cc77df0dc6d4733df7c371b51cc01df0dc6d4733d43c371b51cdf50f0dc6d47350f7c371b51cdf50a0dc6105b1d4283718416cf50a0dc6105b3df50371840ac01d40dc6102b50f50371840ac77d40dc6102b7df50371840ac750f0dc6d473
noncomputable def c67tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30064825363) c67trl c67trr
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 272491812949802) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 6 0x370371b0000c0000), (unpackWindows 21 3 6 0xa5a17df7cf7df1df7d43df0077d42967df50f7d41df5143d400751f50f3d43c750f7d428f50a1d42942870001c0000), c67t⟩
theorem c67tlll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlll.values = true := by
  decide +kernel
theorem c67tllr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tllr.values = true := by
  decide +kernel
theorem c67tll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128711583538016) c67tlll c67tllr (by decide +kernel) c67tlll_closed c67tllr_closed
theorem c67tlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tlr.values = true := by
  decide +kernel
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 182110908374049) c67tll c67tlr (by decide +kernel) c67tll_closed c67tlr_closed
theorem c67trll_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trll.values = true := by
  decide +kernel
theorem c67trlr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trlr.values = true := by
  decide +kernel
theorem c67trl_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 131801569238866) c67trll c67trlr (by decide +kernel) c67trll_closed c67trlr_closed
theorem c67trr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67trr.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 2) c67tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30064825363) c67trl c67trr (by decide +kernel) c67trl_closed c67trr_closed
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 2) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 272491812949802) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 15455043277
noncomputable def c68tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x122870000dc21291340000100400000000c4011d238011a660077d200370a647df4800dc2991f48e004699801df48011a2990748e003719507d23800dc6540a452000003000000000000c00a1c8000003000074800002831f7d200468a64
noncomputable def c68tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d22800dc5119f48a003714467d22800dc50780000003107021d22800dc507922910001203648a5c00046a05f7d20dc65c3948a440003712401d20dc65c391df48469970e5f7d211a65c391df48371970e4748a00000702
noncomputable def c68tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2001750875193) c68tll c68tlr
noncomputable def c68trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x48a440000343d2291000012137d228000345c9f48a0046a05e7d228000445a92287000008037df7dc65c7d2801df71971f4a1df7dc65c7d29f7df69971f4a0077da65c7d2877df69971f4a0001dc65c7d28748a0046a05e
noncomputable def c68trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1df7c371949cdf7df0dc652737df7c469949cc01df11a652731df7c469949cc01df0dc652731d22801205d1c77d211a80e2b7df4846a038adf7d20dc50e2b00748371438ac77d20dc50e2b0074846a038adf48a00481747
noncomputable def c68tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30064824851) c68trl c68trr
noncomputable def c68t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31836282698) c68tl c68tr
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0xdc00468371911a6400040000c0000), (unpackWindows 12 3 6 0x7df7c77df0077df7d21df4801d248a45f48a1d22922870001c0000), c68t⟩
theorem c68tll_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tll.values = true := by
  decide +kernel
theorem c68tlr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tlr.values = true := by
  decide +kernel
theorem c68tl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2001750875193) c68tll c68tlr (by decide +kernel) c68tll_closed c68tlr_closed
theorem c68trl_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trl.values = true := by
  decide +kernel
theorem c68trr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68trr.values = true := by
  decide +kernel
theorem c68tr_closed : every (GhostNGram.checkLocal c68M c68S 2) c68tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30064824851) c68trl c68trr (by decide +kernel) c68trl_closed c68trr_closed
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 2) c68t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31836282698) c68tl c68tr (by decide +kernel) c68tl_closed c68tr_closed
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 20575043277
noncomputable def c69tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x50a1c00037085429000001b800000000031004f7d400370a6c50f50000029b077d400370a6c7df5000dc29b0f51000371b607d428000d5930751000371b601d428000d59300000000003002872000000c0001d400000a0c3d428000d5931f51000371b60
noncomputable def c69tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x143d401b70f2a7d42800dc607801d401b70f2a1d42800dc6078f50a000007020000000c41c08f50a0037181e7df50371b710477d40dc6dc413df50371b710401d40dc6dc413d428001b7105f50a0006dc4150f50371b7104750a00000702
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128685810572353) c69tll c69tlr
noncomputable def c69trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1c0003504d42870000080350a4c0000343df7df71b71f521df7dc6dc7d48f7df71b71f527d42800034dc801df71b71f523d43dc6dc7d49f50f71b71f520001dc6dc7d48f7d401b70f2a7df5006dc3ca94296000020361d43dc6dc7d4943df71b71f52
noncomputable def c69trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1f7df0dc6d4731df7c371b51ccf7df0dc6d4730077c371b51ccf50f0006d4737d43c001b51cd43df0dc6d4737d4280020416c750a0008105b3d4280020416cf7d40dc6102b50f50371840ac77d40dc6102b7df50371840ac750f0006d473
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2010275778603) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 131752445546282) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0xdc0dc6c001b0000c0000), (unpackWindows 19 3 6 0x1f7df3df7c77df50f7c01df7df50f7d41df5143d400751f50f3d43c750f7d428f50a1d42942870001c0000), c69t⟩
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  decide +kernel
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128685810572353) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2010275778603) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 131752445546282) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 101451277
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf340cdc334cc103070c1f3040cc003300c33c0030c0c0c30f3c30cc
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3300ccc33cf833eccfbf3efccb3323cc80323f37fcd0cc803e
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 101459277
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cdc3343cd0034cc1f3040cd030700c0004cf000c3030f3c30c1
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cf8c03fccb3323ccb032ff340320cc833e
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 101467277
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f37fcd0f34cc1f3073cd030700c3030cf000c3030f3c30c1
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c3fbf3e03f8c03ccfbf320cfb332c0c83323cc8f3e
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 1) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 1) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 101499277
noncomputable def c73tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3f6189be7820ab80037e801e0f9be780fd83e6f9e001e189be7800784df89d001e001be780078000050c00000000601474000018001e037e2740fd8006f9e0
noncomputable def c73tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x780df8629000e37cf5040004df8201000137e28760a38003d21002efc4dfa0000000320101ee37cdfa000bcdf37e801ef37cdfa00003f14201
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3101636584) c73tll c73tlr
noncomputable def c73trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x62843820000fc10e08000626fc5d3c140000e0800000643823c1401bf1740003e6fc5d000f37cf50407ecdf3d41000efc4f504003be6fc5d
noncomputable def c73trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7e8df883301fb37e20cc003bf14813000e37e204c003cdf8813000ef9eafda0a380004030000f9eae78000627ab9e000efc33b080038003813
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032134831006) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33971715393) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x137e06fc3f147e2737cc6f9e26f7cde01bc0018000), (unpackWindows 6 3 5 0x7e80f03c15051c0038000), c73t⟩
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tll.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlr.values = true := by
  decide +kernel
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3101636584) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trl.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trr.values = true := by
  decide +kernel
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032134831006) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33971715393) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 101507277
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cc3333ff0c030c0c33c3cf000c303030c0ff0
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd0f373cd3307cc13f300c1c3040cd
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf803ec0f833eccc8f3200cb0320ccbf32
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0ccc3f30cfc30ffb3fefcf80fec3f8c03
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 1) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 1) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 101515277
noncomputable def c75tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6a9b1ac55524a680715543fe401c5553ff90071554929a0001430079000050c0000000060147400001806a9a0001431aa68071554
noncomputable def c75tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aab80038f0535d1ac6b80f2746b1ae0fc9d1ac6b80f270071ae03fe51ac5553ff946b1554535c01c6b83f270071ae0
noncomputable def c75tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2518669792596) c75tlll c75tllr
noncomputable def c75tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e438d78e64a38003e216a9a38d78e64a68e35e3992b758d63c000000032016ab638d63c24ad8e358f06ab758d63c1aa38003e21
noncomputable def c75tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f250071c5dffe558d78e54d50071c5d3c9401c71740795635e39ffe438d78e5aa6d635e39929b58d78e4ff95635e39
noncomputable def c75tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1097647480377) c75tlrl c75tlrr
noncomputable def c75tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519937857776) c75tll c75tlr
noncomputable def c75trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c951af36d8f25007cb9efc9401f2e794d546bcdb63c940000e0800000643823c951ac71b7f2546b1c6d53540000e094d5007cb9e
noncomputable def c75trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfffc6bcfcafc9558d5b18003c6bcfca01ff1af3f2bf250e356c65354000db1bf2500036c6535438d5b194d556356c6
noncomputable def c75trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4339333320118) c75trll c75trlr
noncomputable def c75trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1aa6d63872b01e438e1cacff90e3872bffe438e1cadaa68e3872b6a8e000100e4a38000403000e000e44e4a68e3872b
noncomputable def c75trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3fffd635973fffe38d65cc07fd6359733fff58d65cc07f8e3597301e558e1cacff9563872bffe558e1cacfff8e35973
noncomputable def c75trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2518686074667) c75trrl c75trrr
noncomputable def c75tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4397986467786) c75trl c75trr
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431640415341) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a8e358d6201c40018000), (unpackWindows 15 3 5 0x1fffcfff80ffffe47fc8079494d6a9bf928f2529aa928ed51c0038000), c75t⟩
theorem c75tlll_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tlll.values = true := by
  decide +kernel
theorem c75tllr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tllr.values = true := by
  decide +kernel
theorem c75tll_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2518669792596) c75tlll c75tllr (by decide +kernel) c75tlll_closed c75tllr_closed
theorem c75tlrl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tlrl.values = true := by
  decide +kernel
theorem c75tlrr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tlrr.values = true := by
  decide +kernel
theorem c75tlr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1097647480377) c75tlrl c75tlrr (by decide +kernel) c75tlrl_closed c75tlrr_closed
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519937857776) c75tll c75tlr (by decide +kernel) c75tll_closed c75tlr_closed
theorem c75trll_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trll.values = true := by
  decide +kernel
theorem c75trlr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trlr.values = true := by
  decide +kernel
theorem c75trl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4339333320118) c75trll c75trlr (by decide +kernel) c75trll_closed c75trlr_closed
theorem c75trrl_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trrl.values = true := by
  decide +kernel
theorem c75trrr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trrr.values = true := by
  decide +kernel
theorem c75trr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2518686074667) c75trrl c75trrr (by decide +kernel) c75trrl_closed c75trrr_closed
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 2) c75tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4397986467786) c75trl c75trr (by decide +kernel) c75trl_closed c75trr_closed
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 2) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431640415341) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 101531277
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff40fdc3f4cc103070c1f304cccc030c0c33c0030c0c0c30f3c3ccc
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc03330cf3e0cfb33efcfbf32ccc8f32c0c8ffdfff40320ccb03e
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 101539277
noncomputable def c77tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff7c3d3307cc133f40c1c033c0133c0030c0c3c30f3c30c1
noncomputable def c77tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cc3300ccc33cf833eccfbf3e30f8f32fcc8332fff4032cccbc3e
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c77t⟩
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tl.values = true := by
  decide +kernel
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 1) c77tr.values = true := by
  decide +kernel
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 1) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 101547277
noncomputable def c78tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffd0ff4cc1f3073fd030700cf030cf000c3030f3c30c1
noncomputable def c78tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3f3fbf3e33f8c03ccfbf320cfb332c0c83323cc8f3e
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c78t⟩
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tl.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 1) c78tr.values = true := by
  decide +kernel
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 1) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 101571277
noncomputable def c79tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cc333300c3fc3ff03033cf00fc0c3000c303033c33f0
noncomputable def c79tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff040fd0f073c13f070c13307fcccf30fcc0307cc1
noncomputable def c79tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c79tll c79tlr
noncomputable def c79trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfb03eccc8f32fcc8032c0c8ffd0ff73fdfff4332
noncomputable def c79trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3300ccc3f30f0fe0ffbf3eccf8f3e03fb3fe
noncomputable def c79tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c79trl c79trr
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79tll_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tll.values = true := by
  decide +kernel
theorem c79tlr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tlr.values = true := by
  decide +kernel
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c79tll c79tlr (by decide +kernel) c79tll_closed c79tlr_closed
theorem c79trl_closed : every (GhostNGram.checkLocal c79M c79S 1) c79trl.values = true := by
  decide +kernel
theorem c79trr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79trr.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 1) c79tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c79trl c79trr (by decide +kernel) c79trl_closed c79trr_closed
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 101579277
noncomputable def c80tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33333ccc030c0cc333cf03fc0c3000c303033c3ff0
noncomputable def c80tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff4fc1ff040fdf3043c103070c133073c1
noncomputable def c80tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c80tll c80tlr
noncomputable def c80trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cf8f32fcc803ec0c83323ff7ffd00cb332
noncomputable def c80trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0cc03330fcc3c3f83fe3cfbf3e03fb3fe
noncomputable def c80tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c80trl c80trr
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c80t⟩
theorem c80tll_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tll.values = true := by
  decide +kernel
theorem c80tlr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tlr.values = true := by
  decide +kernel
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c80tll c80tlr (by decide +kernel) c80tll_closed c80tlr_closed
theorem c80trl_closed : every (GhostNGram.checkLocal c80M c80S 1) c80trl.values = true := by
  decide +kernel
theorem c80trr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80trr.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 1) c80tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c80trl c80trr (by decide +kernel) c80trl_closed c80trr_closed
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 1) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 101595277
noncomputable def c81tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f30300c00f3330f0000c0c0300c3c0c00c
noncomputable def c81tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cb03fd30ff730c10030700c10c30403fd
noncomputable def c81tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c81tll c81tlr
noncomputable def c81trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f8c33e003f8033e00ccb033230ccb033e
noncomputable def c81trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0ccfc30ff0c0fc3cc00c30c3cc30f0fc3
noncomputable def c81tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12291) c81trl c81trr
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c81t⟩
theorem c81tll_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tll.values = true := by
  decide +kernel
theorem c81tlr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tlr.values = true := by
  decide +kernel
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c81tll c81tlr (by decide +kernel) c81tll_closed c81tlr_closed
theorem c81trl_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trl.values = true := by
  decide +kernel
theorem c81trr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81trr.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 2) c81tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12291) c81trl c81trr (by decide +kernel) c81trl_closed c81trr_closed
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 2) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 104643277
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323307cc100c80c100c3030c0330c1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcf8c03330f33e3ccbf320cf8f3e
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 2667843277
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332ccc8c32f304032f0c80c1c30700c00c3030c004cc1
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc0f300fc03330f33e3cfbcf2fcc8cf20cfbf3e
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 15467843277
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33323ccbc32f3040320cc80c1c30700c00c3030f004cc1
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3f0ffc03fcf8c03330c33eccf8c3e33cbcf2f0f8f3e
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 111043277
noncomputable def c85tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3323307cc100c80c100c3030c0330c1
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcf8c03330f33e3ccbf320cf8f3e
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c85t⟩
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tl.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 1) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 1) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 117443277
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ca38003a21000f48b68e4000000320101dc3a4daa007736936a80001488c8040770e9150c01dcda45430000369118000000000601474000018001dc00014300770e916a8
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe000dc4c003d2237133b9516d2718ee54db49c6728e000100c00045b489e000136d227800044643823b940000e0800000643823b9401d2278ee500749c6
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025956409) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9b6916d003a36931d26da44748d26da45b488c0018000), (unpackWindows 5 3 5 0xee3b94e51c0038000), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025956409) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 1400643277
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3c940000e0800000643823ee43e55d640790f1572995a2000f8c77b90f957590000000c804fb90078b54dee401f2d52d16000018000000000601474000018001e400014324a38003c21
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfbd8f9593bdef63e564ec0038003913928e000100e568800060f01f63c564ef7bdf2aedcadcac000e38807df2aedcadcac01f2b18003e2aedca3ef7cabb72b72b00038f2
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1040724757150) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3e00781f2a3c540018000), (unpackWindows 12 3 5 0xdef67dec07dee56dee47dc80794ad13c95251c0038000), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1040724757150) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 3960643277
noncomputable def c88tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8e223d57cc4fd957d575901e43d55ca64a38003d218b0e000f4865688f55f31ef65eafad50fd9007ab54ef65aafad51874000018000000000601474000018001e400014300000003201
noncomputable def c88tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x311c6abeac6ecadeafab1bb2b6abeac6b45801eaa7b116007aa9eb471aafab1b116000038200000190e08f25000038295a35f57d86388d7d5f61b4580000e08f25007aa9e
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112791721817) c88tll c88tlr
noncomputable def c88trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb4715f563eb11c57d58fac4703d563ebb2b0f558fab4703d563ebb2b57d58fab470000e3abbdefaaeecaecac000e3a807efaaeecac471eafab18003eaaeeca3f7beabbb2b11c00038ea
noncomputable def c88trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2568fabec578e23eafb15e568eabec5795a201eb15e388807ac578e23aafb15c07e8f5593b3f7b5f564ee388800060f8b0e000100e568800060f000e000e44fbded7d593b
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2517790360579) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3100021353158) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1eafb55f007aafaa3d540018000), (unpackWindows 18 3 5 0x3bde9fbd01fb88e2d1c7656ef647ec8079471195a388b2d161e4a8b0f251c0038000), c88t⟩
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tll.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlr.values = true := by
  decide +kernel
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112791721817) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trl.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trr.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2517790360579) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3100021353158) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
