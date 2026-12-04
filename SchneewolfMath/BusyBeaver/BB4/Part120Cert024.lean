import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2315M : Machine 4 := unpackMachine4 17772929337
noncomputable def c2315tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4480f3b3c4beb3b42cf2afaced0b3cabeb0b42cf0044c2d0b3c4beb0b42cf0044ced0b3c000879da09000059736900009685a0900004ed06900000000060000042d0690000003cda400022e76824
noncomputable def c2315tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x225e79da151f579e76854225f685a1512fad973b3cabeb65cecf1f57da16854abeb35cecf0044cd73b3c4beb35cecf12fac173b3cabea03cecf0044c173b3cabeb05cecf0044d973b3c
noncomputable def c2315tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304194661180) c2315tlll c2315tllr
noncomputable def c2315tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x225e79ae755f579e6b9d5225f682e75489780079d57d5e001e755f57da0b9d500090b2e6940002e6d2010008001e6940005a0d2017d5eb9da1500000003201000079b48040024ecb9a5
noncomputable def c2315tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x225e03ceab9f5780f3aae225f3b42ab8897c2d0aae7d5f0b42ab9f57ced0aae225e0002a79f57cecb9d500080001239f57c2cb9d57d5eb9ae754897c2cb9d5225f3b2e755f578000a9e
noncomputable def c2315tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590472460757) c2315tlrl c2315tlrr
noncomputable def c2315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590472505428) c2315tll c2315tlr
noncomputable def c2315trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x93b412d800200f34b67d5eb9daab9f579e76aae225eb9daab800242d04b67d5f685aab9f57d973aae225f685aab9f57cd73aae7d5f05ceab8897cd73aae225f65ceab88979e76aae
noncomputable def c2315trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4beab9d970eafaae765c3abea79d970c0449e765c34bea79d970c044ae765c34beb685970eafa80003830113685970c0448000383000935cd2d800259734b64bea0000e0eafada165c3
noncomputable def c2315trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 605500598) c2315trll c2315trlr
noncomputable def c2315trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4beb0b2df3eafac2cb7cfabeab9adf3c044ae6b7cf4beab9adf3c044c2cb7cf4bea79adf3eafada0b7cf011279adf3c044da0b7cf4bea001df3eafa80077cf4beb682df3eafa9e6b7cf
noncomputable def c2315trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4beb65cd76eafad9735db4beb35cd76d2fac1735dbabeb05cd76eafacd735db4bea03cd76d2faced05dbabeb3b4176d2fac2d05db4beb3b2df3eafacecb7cfabeb0b4176eafa80f35db
noncomputable def c2315trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18470451151) c2315trrl c2315trrr
noncomputable def c2315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387859407) c2315trl c2315trr
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590492416686) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x5cec79dad0b59739ae705cc079ced085a13b2e165ae6b3cd7682c0038000), (unpackWindows 7 3 5 0x157d52fabeaf225e02240020000), c2315t⟩
theorem c2315tlll_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tlll.values = true := by
  decide +kernel
theorem c2315tllr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tllr.values = true := by
  decide +kernel
theorem c2315tll_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304194661180) c2315tlll c2315tllr (by decide +kernel) c2315tlll_closed c2315tllr_closed
theorem c2315tlrl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tlrl.values = true := by
  decide +kernel
theorem c2315tlrr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tlrr.values = true := by
  decide +kernel
theorem c2315tlr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590472460757) c2315tlrl c2315tlrr (by decide +kernel) c2315tlrl_closed c2315tlrr_closed
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590472505428) c2315tll c2315tlr (by decide +kernel) c2315tll_closed c2315tlr_closed
theorem c2315trll_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trll.values = true := by
  decide +kernel
theorem c2315trlr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trlr.values = true := by
  decide +kernel
theorem c2315trl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 605500598) c2315trll c2315trlr (by decide +kernel) c2315trll_closed c2315trlr_closed
theorem c2315trrl_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trrl.values = true := by
  decide +kernel
theorem c2315trrr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trrr.values = true := by
  decide +kernel
theorem c2315trr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18470451151) c2315trrl c2315trrr (by decide +kernel) c2315trrl_closed c2315trrr_closed
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387859407) c2315trl c2315trr (by decide +kernel) c2315trl_closed c2315trr_closed
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 2) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590492416686) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 17772929377
noncomputable def c2316tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e2d2010008001e29400000032014beb15c6cf2afac571b3c000078b48052fa80f1b3cabea03c6cf000045716900000000060000000f1690011203c6cf0044c571b3c
noncomputable def c2316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22e369a6225e03c6ab9f578000a9e000800012388978000a9e000878da699f57ae2b8cd225e001e3540022e2b8cd225e78ae335f579e2b8cd225eb8ae335f5780078d5
noncomputable def c2316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 568506573) c2316tll c2316tlr
noncomputable def c2316trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4480077c74bea001df1d2fa80003837d5eb8da7580448000383abea0000e0c8979e369d67d5e78da75800200f14b6225f15c6ab9f57c571aae000915c52d8897ae369d6
noncomputable def c2316trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4be715c576eaf9c5715db4be603c576eaf980f15db012715c576d2faae2b7c7abeab8adf1eafa9e2b7c7011278adf1d2fa9e2b7c70112b8adf1c04980f15db
noncomputable def c2316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2953461135303) c2316trl c2316trr
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153792871086) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x22b880f15c5678ac0038000), (unpackWindows 7 3 5 0x157d52fabeaf225e02240020000), c2316t⟩
theorem c2316tll_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tll.values = true := by
  decide +kernel
theorem c2316tlr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tlr.values = true := by
  decide +kernel
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 568506573) c2316tll c2316tlr (by decide +kernel) c2316tll_closed c2316tlr_closed
theorem c2316trl_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trl.values = true := by
  decide +kernel
theorem c2316trr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316trr.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2953461135303) c2316trl c2316trr (by decide +kernel) c2316trl_closed c2316trr_closed
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 2) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153792871086) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 17772929437
noncomputable def c2317tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30433fc3cff3f3fcfc0f0f0fc000c3f03000fc3f0fc
noncomputable def c2317tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff00ff83033fc0cc003e003f4f0fdfc3f4f03e
noncomputable def c2317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c2317tl c2317tr
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2317t⟩
theorem c2317tl_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tl.values = true := by
  decide +kernel
theorem c2317tr_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317tr.values = true := by
  decide +kernel
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 2) c2317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c2317tl c2317tr (by decide +kernel) c2317tl_closed c2317tr_closed
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 17772929457
noncomputable def c2318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0330c3fc03fe000f8f03e0c0cc0fc1003f433fc000c003f000304f0fd
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c2318t⟩
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 2) c2318t.values = true := by
  decide +kernel
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 17772929497
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0fd003040fc1003f4f3fc000c003f00cff3f3fc
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0cc30ff3c3fc03fe000f8f03efc0f83033
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 2) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 17772929537
noncomputable def c2320tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1133ccf2d12d5cf33cb46adb99e66b08969eb99ac6ada7ae66b000266799a400087ae66900005733790000000006000004f33790000003d5e40896e6799ac
noncomputable def c2320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x20007aa52262001eb740000003201000199bc8040001eaf201011203d73112d580f5cc401135ccf2d12d5d733cb45b575ccf2d16d580f5cc4
noncomputable def c2320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569222507700) c2320tll c2320tlr
noncomputable def c2320trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x225a03d5799ab680f55e66adb3ccd798896d7335e66adb5ccd79800257334be000803d52f9ab88000b9e000800012388988000b9e00093ccd2f8896cf335e6
noncomputable def c2320trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12d580078d75b56001e35d2d59eb96cf5b567ae5b3c04480078d74b5799e5b3d6d5e6796cf4c6e0000e0d71b8000383011399e5b3c0449eb96cf
noncomputable def c2320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18387829635) c2320trl c2320trr
noncomputable def c2320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1836232768221) c2320tl c2320tr
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x7ae733c80f5ae673ccc0038000), (unpackWindows 9 3 5 0x35712262d5b4896adab4b5602240020000), c2320t⟩
theorem c2320tll_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tll.values = true := by
  decide +kernel
theorem c2320tlr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tlr.values = true := by
  decide +kernel
theorem c2320tl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569222507700) c2320tll c2320tlr (by decide +kernel) c2320tll_closed c2320tlr_closed
theorem c2320trl_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trl.values = true := by
  decide +kernel
theorem c2320trr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320trr.values = true := by
  decide +kernel
theorem c2320tr_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18387829635) c2320trl c2320trr (by decide +kernel) c2320trl_closed c2320trr_closed
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 2) c2320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1836232768221) c2320tl c2320tr (by decide +kernel) c2320tl_closed c2320tr_closed
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 17772929557
noncomputable def c2321tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc804044c6b1abc4bd71ac6af16f5c6b1abc011203c6af12f580f1abc0000000060000000f169000011ac5a416f580f1abc
noncomputable def c2321tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ade001e334897d6358ad7adf58d62b489780078cd000958d62948979e358ad000158b480400200078a5000878d6295eb79e358ad
noncomputable def c2321tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31642113) c2321tll c2321tlr
noncomputable def c2321trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4be60000e0c897c6b15d67adf1ac5758044800038300091ac52d889780f15d6225e0002679eb7800099e000803c52d9eb780f15d6
noncomputable def c2321trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16f5d6357c75bd678d5f1c044d6357c74bd758d5f1c0449e357c70112001df1d2f580077c75bd6001df1d2f59e357c7
noncomputable def c2321tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1578803135363) c2321trl c2321trr
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), (unpackWindows 7 3 5 0xf5bc897adeb4bd602240020000), c2321t⟩
theorem c2321tll_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tll.values = true := by
  decide +kernel
theorem c2321tlr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tlr.values = true := by
  decide +kernel
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31642113) c2321tll c2321tlr (by decide +kernel) c2321tll_closed c2321tlr_closed
theorem c2321trl_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trl.values = true := by
  decide +kernel
theorem c2321trr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321trr.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1578803135363) c2321trl c2321trr (by decide +kernel) c2321trl_closed c2321trr_closed
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 2) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 17772929597
noncomputable def c2322tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03efc0fbf0fd003f4f0fd000fbf3fc0030433fc000c003f03cff00fc1
noncomputable def c2322tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffc3fc0fff0fffff0330c3fff3fe0cff8f3fe0c0ccf0ff
noncomputable def c2322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2322tl c2322tr
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2322t⟩
theorem c2322tl_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tl.values = true := by
  decide +kernel
theorem c2322tr_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322tr.values = true := by
  decide +kernel
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 2) c2322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2322tl c2322tr (by decide +kernel) c2322tl_closed c2322tr_closed
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 19052929377
noncomputable def c2323tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb8b48040000003201000078b48052fa80f9b3cabeb95c6cf004480f9b3cabea03e6cf0044e571b3c4beb15c6cf2afac571b3c000195c5a400000000180000003c5a400004571690011315c6cf12fae571b3c
noncomputable def c2323tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x897ae36dd6000915c52d800265714b600087cda698002000048e0008b8da69800200f14b6225e7cae3b4897ae2b8ed7d5eb8ae3b48978007cd50008b8ae3340021f2b8cd7d5e001f355f579f2b8ed
noncomputable def c2323tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536901797) c2323tll c2323tlr
noncomputable def c2323trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x44ae2b7c77d5e03e6abc04480077c77d5f95c6abdf57c571aaf225f95c6abc89780f9aaf7d5e0002a7eafa8000383225e0002a7c0448000383225e7cdb759f579f36dd64bea0000e0c897c571aaf
noncomputable def c2323trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2afa80077e7abf603e576d2fa80077e7012603e576d2fde5715dbabf795c576d2fd80f95dbabf715c576c049c5715db4bf715c576d2fa9f2b7c7abeab8adf1c0449f2b7c7abea7cadf1c049e5715db
noncomputable def c2323tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1304242075591) c2323trl c2323trr
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2153840340438) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1f395c62b880f13e56b8ac0038000), (unpackWindows 7 3 5 0x157d52fabeaf225e02240020000), c2323t⟩
theorem c2323tll_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tll.values = true := by
  decide +kernel
theorem c2323tlr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tlr.values = true := by
  decide +kernel
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536901797) c2323tll c2323tlr (by decide +kernel) c2323tll_closed c2323tlr_closed
theorem c2323trl_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323trl.values = true := by
  decide +kernel
theorem c2323trr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323trr.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1304242075591) c2323trl c2323trr (by decide +kernel) c2323trl_closed c2323trr_closed
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 2) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2153840340438) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 19052929577
noncomputable def c2324tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fe03ffbf0fd003f4f0fd000fbf3fc0030433fc000c003f03cff00fc1
noncomputable def c2324tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffff3ff3c3fff0ff0cffcf03ffc0fc30333fffbfffefc0cc30ff
noncomputable def c2324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c2324tl c2324tr
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2324t⟩
theorem c2324tl_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tl.values = true := by
  decide +kernel
theorem c2324tr_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324tr.values = true := by
  decide +kernel
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 2) c2324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c2324tl c2324tr (by decide +kernel) c2324tl_closed c2324tr_closed
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 2412937217
noncomputable def c2325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf03ec3f403e03f8fc10f073c1c304030c0c00c133040fd
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2325t⟩
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  decide +kernel
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 3693097217
noncomputable def c2326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300fb0fd00080fe3f043c1cf040c100c3001c3040fd
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2326t⟩
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  decide +kernel
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 3694697217
noncomputable def c2327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03ec3f403203f8fc10f073c1030403030c3001c3040fd
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2327t⟩
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  decide +kernel
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 4973097217
noncomputable def c2328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03fb00200fb0fe03f73c13f070c100c00c10f070fd
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2328t⟩
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  decide +kernel
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 4974697217
noncomputable def c2329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300fb0fdc0c80fe3f043c1cf040c100c0c30c3040fd
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2329t⟩
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 1) c2329t.values = true := by
  decide +kernel
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 16493097217
noncomputable def c2330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff0fe30cc03ec3f700203fbfc1cf04fc1c304030f0040c10f040fd
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2330t⟩
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 1) c2330t.values = true := by
  decide +kernel
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 16494697217
noncomputable def c2331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f043c1cf040c100c0c30f0070c1
noncomputable def c2331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0fe30cc03e03f70fdc0c80fe
noncomputable def c2331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2331tl c2331tr
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2331t⟩
theorem c2331tl_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tl.values = true := by
  decide +kernel
theorem c2331tr_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331tr.values = true := by
  decide +kernel
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2331tl c2331tr (by decide +kernel) c2331tl_closed c2331tr_closed
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 17773097217
noncomputable def c2332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1f3043c1cf070c100c30300304cc1
noncomputable def c2332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fb0fe30cc03e03f70fdf00b03e
noncomputable def c2332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c2332tl c2332tr
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2332t⟩
theorem c2332tl_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tl.values = true := by
  decide +kernel
theorem c2332tr_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332tr.values = true := by
  decide +kernel
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c2332tl c2332tr (by decide +kernel) c2332tl_closed c2332tr_closed
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 17774697217
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c803e0ff4ffdfff40fd33f40c100c3c300f07cfd
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcc33f0cc3fe03fbcfefff8c3f
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 1133105237
noncomputable def c2334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3c200f80c100c000c03300fd
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2334t⟩
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 1) c2334t.values = true := by
  decide +kernel
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 1133105257
noncomputable def c2335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3300080c20f080c100f40cc00c000c00040fd
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2335t⟩
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  decide +kernel
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 1133105277
noncomputable def c2336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330f0803e030403003300fd
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2336t⟩
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  decide +kernel
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 1133105337
noncomputable def c2337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f330ff40c103f40cc00c03300f303c2
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2337t⟩
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  decide +kernel
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 1133105357
noncomputable def c2338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3300080c20f0830103040cc00c000c00040fd
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2338t⟩
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 1) c2338t.values = true := by
  decide +kernel
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 1133105397
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc33e30ccf330f080fd0ff43cc00c00cc030403e
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 2413425217
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cf03e3f0803e03f83c203f70fdc304030c0c00c133073c2
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 8813585217
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf33ccc333cccff300f83fd0f080c100c033003f433e
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 1133905217
noncomputable def c2342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cf8c333ccc3fd0f080c100c033003f403e
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2342t⟩
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  decide +kernel
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 1134385217
noncomputable def c2343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff330cc3333ccc3c200f80fd00c00c10ff433e
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2343t⟩
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  decide +kernel
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 1134705237
noncomputable def c2344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c333fc83f2cfcbff203f40c1c304ccc00c300cf3330fd
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2344t⟩
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 1) c2344t.values = true := by
  decide +kernel
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 1134705257
noncomputable def c2345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30703d3333ccc00c0c30f033001
noncomputable def c2345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333fcbff200f83f200c8cf2f3cb3f2
noncomputable def c2345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2345tl c2345tr
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2345t⟩
theorem c2345tl_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tl.values = true := by
  decide +kernel
theorem c2345tr_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345tr.values = true := by
  decide +kernel
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2345tl c2345tr (by decide +kernel) c2345tl_closed c2345tr_closed
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 1134705277
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33ffcb3f23fc803ec3f70c103f7ccc00c0ccc03043f2
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 1134705337
noncomputable def c2347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f330ff40c103f4ccc00c030c3f303f2
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2347t⟩
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  decide +kernel
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 2415025217
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3040fdc3f70c100c30300304cc1
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfe30cf03e3fcbff200f8cfe
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 6255505217
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000048e000878ad239ccc00078cd011315df0e5384c577c394b98001f14400000032010001158c8048971e2bbb0000000006000001e2b180c25c78aeec000200078a5
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x225c001d91f09700076474b98000287c04480f172f4e1203c5cbc044800038366260000e0f09c1e2b4de7330000267889c1e2b4de4b9803c5789cca0000383
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988562) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e278ac0038000), (unpackWindows 10 3 5 0x1ccc6138227184b889725cc4e1202240020000), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 2) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988562) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 16495505217
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff70320ff40fdf3f4ffd0f07c010307cf000c0cf00fc3c3d
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcc3ff0ffcfffff83fe3ff8cfe00f80fef3f8c33
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 19055505217
noncomputable def c2351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbcfd0fc803e0f040fd00c03f00304cfd
noncomputable def c2351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f3ffbffe30cfc3f
noncomputable def c2351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2351tl c2351tr
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351tl_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tl.values = true := by
  decide +kernel
theorem c2351tr_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351tr.values = true := by
  decide +kernel
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2351tl c2351tr (by decide +kernel) c2351tl_closed c2351tr_closed
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 3692953217
noncomputable def c2352tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffd000f803fd30ff40ffd300f400fd000c000c103f04c0fd
noncomputable def c2352tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c3ff30c33c33cf00fcc33f303ff830330c3cc0ff3
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2352t⟩
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tl.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352tr.values = true := by
  decide +kernel
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 2) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 4972953217
noncomputable def c2353tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9161df37c52458001df1591600077c5000877cdf140004deb201000000006000000003201000077ac80400200077a5
noncomputable def c2353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8f9be2b9916000089e000803be2b8002000048e000937cdf149164df37c5645937cdf14916000089e
noncomputable def c2353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723923904453) c2353tll c2353tlr
noncomputable def c2353trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12203be6cc00000ef5930000f9bd64c0448000383645803be3389163e6f8ce6458f9be33a2c88000383
noncomputable def c2353trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b2337cd8fe2c89df363f012337cd8fe2c8800763f0122f9be6ce2c8be6f9b30122001d8fc0489df363f
noncomputable def c2353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390284499379) c2353trl c2353trr
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 624381851854) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f99df37cde03bc0038000), (unpackWindows 6 3 5 0x22c88091645848b00020000), c2353t⟩
theorem c2353tll_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tll.values = true := by
  decide +kernel
theorem c2353tlr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tlr.values = true := by
  decide +kernel
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723923904453) c2353tll c2353tlr (by decide +kernel) c2353tll_closed c2353tlr_closed
theorem c2353trl_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trl.values = true := by
  decide +kernel
theorem c2353trr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353trr.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390284499379) c2353trl c2353trr (by decide +kernel) c2353trl_closed c2353trr_closed
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 2) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 624381851854) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 8812953257
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c03fe0c0cc03f303f0400fd000c0030c00304003e
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 2) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 8812953457
noncomputable def c2355tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x79b480400200079a50000000c80491b4dae8d4b46d36ba350000356d201b46cb6ba3500022dae8d4246cb6ba35091b00ee8d40000000060000200ee8d4b46c03ba3500024dae8d4
noncomputable def c2355tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x91b00079d5b46c001e75491b1e6d5c5b46cd5b57140021e6d5c5b46c79b57163689e6db390008d5b5716368b56db398da2001ece4048b56db39012279b6ce491b356d5c5
noncomputable def c2355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 19461602105) c2355tll c2355tlr
noncomputable def c2355trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8daa0000e0c0002dab693b46c03cead800200f3ab6246c03cead80448000383246d36aeadad1b2dabab6000936aead80022dabab6246c0002a7ad1b0000a9e246cb6aeadad1b4dabab6
noncomputable def c2355trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4880f36db8da203cdb6c048cdab6db0122b6adb6e368adab6db8da336adb6e36a9e6d72f012a001dd3e36ab56d72f000003cda4c04ab56d72f012a79b5cbe36a800774f
noncomputable def c2355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81442451) c2355trl c2355trr
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ccf36b56d9b56b6ac0038000), (unpackWindows 6 3 5 0x2d1b12368da202440020000), c2355t⟩
theorem c2355tll_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tll.values = true := by
  decide +kernel
theorem c2355tlr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tlr.values = true := by
  decide +kernel
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 19461602105) c2355tll c2355tlr (by decide +kernel) c2355tll_closed c2355tlr_closed
theorem c2355trl_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trl.values = true := by
  decide +kernel
theorem c2355trr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355trr.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81442451) c2355trl c2355trr (by decide +kernel) c2355trl_closed c2355trr_closed
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 2) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 16492953217
noncomputable def c2356t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc03fe0c0cc03f33c0f400fd000c000c103f04003e
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2356t⟩
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 2) c2356t.values = true := by
  decide +kernel
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 17773113217
noncomputable def c2357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc103f43c1cf04fc1c304cc100c30300307cc1
noncomputable def c2357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbc0200fb03ecff4ffd33f7cfd0ff7ffd
noncomputable def c2357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2357tll c2357tlr
noncomputable def c2357trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfffe30cfc330ffb3fec3f8cfef3f8ffe
noncomputable def c2357trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcffff0fccff3fcfff330ffcff
noncomputable def c2357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c2357trl c2357trr
noncomputable def c2357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2357tl c2357tr
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2357t⟩
theorem c2357tll_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tll.values = true := by
  decide +kernel
theorem c2357tlr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tlr.values = true := by
  decide +kernel
theorem c2357tl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2357tll c2357tlr (by decide +kernel) c2357tll_closed c2357tlr_closed
theorem c2357trl_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357trl.values = true := by
  decide +kernel
theorem c2357trr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357trr.values = true := by
  decide +kernel
theorem c2357tr_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c2357trl c2357trr (by decide +kernel) c2357trl_closed c2357trr_closed
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2357tl c2357tr (by decide +kernel) c2357tl_closed c2357tr_closed
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 17774713217
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03f80fd33f40c100c3c300f07cfd
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 3757761217
noncomputable def c2359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c0fe00fb03ec3fb0c1330700100c30300304002
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c2359t⟩
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  decide +kernel
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 3758241217
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f00c3c00fe300cc3033c000830c2000c0c00100304003e
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 2) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 3758609217
noncomputable def c2361tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x12eadd1fc097c0000201012ea52b78004bd14ade0012fba2b7800002b74790bf2e002b78097c0072790000000006030438000180000147d1e4004b814ade0
noncomputable def c2361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4b8e4fe6125f000295b497e015ba5d0008a56e974002515ba5dbe08000e47497c2b7453d0000fa3c8040006e8f201e5f000014340026e8fa5d
noncomputable def c2361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2361tll c2361tlr
noncomputable def c2361trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x947d1af80022b746be000947c6ed80022b71bb625f801c9af8002000068e00080026ed897c6e8a56d25f0a5295b497c514a56dbe080000e0897e0071bb6
noncomputable def c2361trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x46a95b8d3011b456e34efc680038cb011bba3e34c046815b8d3012e056f11c04ba95bc47012e000309efcb8003c47012fba3f11c04bd15bc47
noncomputable def c2361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18924700803) c2361trl c2361trr
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 651762640237) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x28ada95b02b6add28fa0072dd1fba2a8a5294a029400280018000), (unpackWindows 7 3 5 0x4bf097c5f97012f7c100020000), c2361t⟩
theorem c2361tll_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tll.values = true := by
  decide +kernel
theorem c2361tlr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tlr.values = true := by
  decide +kernel
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2361tll c2361tlr (by decide +kernel) c2361tll_closed c2361tlr_closed
theorem c2361trl_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trl.values = true := by
  decide +kernel
theorem c2361trr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361trr.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18924700803) c2361trl c2361trr (by decide +kernel) c2361trl_closed c2361trr_closed
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 2) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 651762640237) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 3758625217
noncomputable def c2362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc004ff0ffc0cf000c0c30f0c3cf0
noncomputable def c2362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf370cdc30700d0334ccd
noncomputable def c2362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2362tll c2362tlr
noncomputable def c2362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f833eccf8f3230c8332ccc803e
noncomputable def c2362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333ccf30ffb3fe30ccff3
noncomputable def c2362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2362trl c2362trr
noncomputable def c2362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2362tl c2362tr
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2362t⟩
theorem c2362tll_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tll.values = true := by
  decide +kernel
theorem c2362tlr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tlr.values = true := by
  decide +kernel
theorem c2362tl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2362tll c2362tlr (by decide +kernel) c2362tll_closed c2362tlr_closed
theorem c2362trl_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362trl.values = true := by
  decide +kernel
theorem c2362trr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362trr.values = true := by
  decide +kernel
theorem c2362tr_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2362trl c2362trr (by decide +kernel) c2362trl_closed c2362trr_closed
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2362tl c2362tr (by decide +kernel) c2362tl_closed c2362tr_closed
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 3758689217
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1c0f43c103070c1cf073f03fc0cf000c0c300fc3001
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc330ffb3fe303c03e03fb3fdc3f43fd00cb0fe
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 1) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 3758697217
noncomputable def c2364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f0fe30cc03ec3f403203f8fc10f073c1030403030c3001c3040fd
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2364t⟩
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 1) c2364t.values = true := by
  decide +kernel
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 3759361217
noncomputable def c2365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300f8fc100c80fe0f040c1c3070f000c00f0c0073c1
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2365t⟩
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 1) c2365t.values = true := by
  decide +kernel
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 3759729217
noncomputable def c2366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1c007301030733000c0c300cc0f30
noncomputable def c2366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2cf340320cc80cdcf0700dcc370cd
noncomputable def c2366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2366tll c2366tlr
noncomputable def c2366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe0cfb33e03f803e0fcb3f23fcb03e
noncomputable def c2366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303cf0f333ccf3cff8c333cccff3
noncomputable def c2366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2366trl c2366trr
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2366t⟩
theorem c2366tll_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tll.values = true := by
  decide +kernel
theorem c2366tlr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tlr.values = true := by
  decide +kernel
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2366tll c2366tlr (by decide +kernel) c2366tll_closed c2366tlr_closed
theorem c2366trl_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366trl.values = true := by
  decide +kernel
theorem c2366trr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366trr.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2366trl c2366trr (by decide +kernel) c2366trl_closed c2366trr_closed
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 1) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 3759809217
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdc3f43fd3f043c1cf0703d0304ff0c0043f000c0cf0cfc30c1
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cc3fecff8c0f03f8ff200f83f203cb0f2cfcb0fe
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 1) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 3759889217
noncomputable def c2368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1cf0730103070c1ccc0f3000c0c300cc3001
noncomputable def c2368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc833203c83f20f373cdcc340cdc334032
noncomputable def c2368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2368tll c2368tlr
noncomputable def c2368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3303cc3fecff8c33ccf80fe00fb03e0cfb0fe
noncomputable def c2368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf3fccc0f33cc3f3cfccf0f
noncomputable def c2368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2368trl c2368trr
noncomputable def c2368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2368tl c2368tr
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2368t⟩
theorem c2368tll_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tll.values = true := by
  decide +kernel
theorem c2368tlr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tlr.values = true := by
  decide +kernel
theorem c2368tl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2368tll c2368tlr (by decide +kernel) c2368tll_closed c2368tlr_closed
theorem c2368trl_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368trl.values = true := by
  decide +kernel
theorem c2368trr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368trr.values = true := by
  decide +kernel
theorem c2368tr_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2368trl c2368trr (by decide +kernel) c2368trl_closed c2368trr_closed
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2368tl c2368tr (by decide +kernel) c2368tl_closed c2368tr_closed
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 3759969217
noncomputable def c2369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3073f000c0cf00fc0ff0
noncomputable def c2369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb3fd00cb0fd3f0703d03f43fd
noncomputable def c2369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c2369tll c2369tlr
noncomputable def c2369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf3fe30cf0fe3fc803e03f83fe
noncomputable def c2369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3cc0f0fcf3f33fccccf
noncomputable def c2369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c2369trl c2369trr
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2369t⟩
theorem c2369tll_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tll.values = true := by
  decide +kernel
theorem c2369tlr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tlr.values = true := by
  decide +kernel
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c2369tll c2369tlr (by decide +kernel) c2369tll_closed c2369tlr_closed
theorem c2369trl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369trl.values = true := by
  decide +kernel
theorem c2369trr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369trr.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c2369trl c2369trr (by decide +kernel) c2369trl_closed c2369trr_closed
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 5037809217
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3302c30b0cd33040cdc008f30030433000c0c30ccc30c1
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0f333ccf330ccf33303f0fe0ffb33ec0f833e03fb3fe
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 5037825217
noncomputable def c2371tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc08c30203334c002330083330003040c30000c030300f0c000cd
noncomputable def c2371tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0f0cc3c3c330cccc300f003f80cfe33308003e030f83033
noncomputable def c2371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c2371tl c2371tr
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2371t⟩
theorem c2371tl_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tl.values = true := by
  decide +kernel
theorem c2371tr_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371tr.values = true := by
  decide +kernel
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 2) c2371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c2371tl c2371tr (by decide +kernel) c2371tl_closed c2371tr_closed
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 5037833217
noncomputable def c2372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033400c10330400cd00cc03330000c03030cc0c33330
noncomputable def c2372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f8c03e00cf8c33e03308ccc233334c00230308003e
noncomputable def c2372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c2372tll c2372tlr
noncomputable def c2372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc03330cccf333330ff83033033f8ccfe00ffb3033
noncomputable def c2372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33c30cfcc33c3ccfcc03c330f0f3cf3cf30c03f330f
noncomputable def c2372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c2372trl c2372trr
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2372t⟩
theorem c2372tll_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tll.values = true := by
  decide +kernel
theorem c2372tlr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tlr.values = true := by
  decide +kernel
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c2372tll c2372tlr (by decide +kernel) c2372tll_closed c2372tlr_closed
theorem c2372trl_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372trl.values = true := by
  decide +kernel
theorem c2372trr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372trr.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c2372trl c2372trr (by decide +kernel) c2372trl_closed c2372trr_closed
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 2) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 5037889217
noncomputable def c2373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04ff003043f000c0c30cfc30c1
noncomputable def c2373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c33303c0fec3f803ecff7002c0f83fe
noncomputable def c2373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2373tl c2373tr
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2373t⟩
theorem c2373tl_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tl.values = true := by
  decide +kernel
theorem c2373tr_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373tr.values = true := by
  decide +kernel
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2373tl c2373tr (by decide +kernel) c2373tl_closed c2373tr_closed
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 5037913217
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fe03cf800fe000f8c00203f08c03e003f400c1033073030000c0303003cc0c0fd
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33c300fcc03c33cfccfcc03f30cfcc303303ff8cffecc0cc3ff3
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 2) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 5038609217
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33e300f8033e300c80ccd33334003e033073330003040330000c330300ccc0c0cd
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ccfcc33c3ccfcc03f3cf30c03c30cfcc3cf30330c3ccc3fe303f803fe0c0cc3cf3
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 2) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 5038625217
noncomputable def c2376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323f370320f340cdc3373cd0304ff0ffc0cf000c0c30f3c30c1
noncomputable def c2376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf33cf3fe30ccff3c3fb33e03fb03e3cc803e0cf83fe
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2376t⟩
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tl.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376tr.values = true := by
  decide +kernel
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 1) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 5038689217
noncomputable def c2377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd0f073c13f04ff003043f000c0c30cfc30c1
noncomputable def c2377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcfcff8c33303c0fec3f803ecff7032c0f83fe
noncomputable def c2377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2377tl c2377tr
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2377t⟩
theorem c2377tl_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tl.values = true := by
  decide +kernel
theorem c2377tr_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377tr.values = true := by
  decide +kernel
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2377tl c2377tr (by decide +kernel) c2377tl_closed c2377tr_closed
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 5038697217
noncomputable def c2378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc3f8c3300fb0fdc0c80fe3f043c1cf040c100c0c30c3040fd
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2378t⟩
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  decide +kernel
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 5038713217
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f8003e003f8c0fd000c3303000304c032
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3f300f0cf3f33f333ff830330cfcc300f
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 2) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 5039409217
noncomputable def c2380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cb032ccc83cd03370cdcf370c13fc00c13cc00300cc333033c0cc1
noncomputable def c2380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333cff33ccccf3303f3fec3f83feccf803ec0f833e03f8c33
noncomputable def c2380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2380tl c2380tr
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2380t⟩
theorem c2380tl_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tl.values = true := by
  decide +kernel
theorem c2380tr_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380tr.values = true := by
  decide +kernel
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2380tl c2380tr (by decide +kernel) c2380tl_closed c2380tr_closed
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 5039425217
noncomputable def c2381tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03200f0403cd03f343ff0000c030f0033c000c1
noncomputable def c2381tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3c30330c03c00fe30fc8cff2000f80cfe
noncomputable def c2381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2381tl c2381tr
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c2381t⟩
theorem c2381tl_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tl.values = true := by
  decide +kernel
theorem c2381tr_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381tr.values = true := by
  decide +kernel
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 2) c2381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2381tl c2381tr (by decide +kernel) c2381tl_closed c2381tr_closed
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 5039433217
noncomputable def c2382tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd03f3400c103f0403cd00fc03ff0000c030f0cc3c33ff0
noncomputable def c2382tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfe333f8cf3e003f8c0fe33fc8003e300c80cf230fc8c03e
noncomputable def c2382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2382tll c2382tlr
noncomputable def c2382trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff30c03c3f33cfccf33f30c0cf303330ff80ffe33ff80f33
noncomputable def c2382trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c33cfccf3c3fcfcc33c3ccf0fc3f3f0f0c33f3ccf
noncomputable def c2382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2382trl c2382trr
noncomputable def c2382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2382tl c2382tr
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2382t⟩
theorem c2382tll_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tll.values = true := by
  decide +kernel
theorem c2382tlr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tlr.values = true := by
  decide +kernel
theorem c2382tl_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2382tll c2382tlr (by decide +kernel) c2382tll_closed c2382tlr_closed
theorem c2382trl_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382trl.values = true := by
  decide +kernel
theorem c2382trr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382trr.values = true := by
  decide +kernel
theorem c2382tr_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2382trl c2382trr (by decide +kernel) c2382trl_closed c2382trr_closed
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 2) c2382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2382tl c2382tr (by decide +kernel) c2382tl_closed c2382tr_closed
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 5039489217
noncomputable def c2383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc10ff70c10f073c1cfc0ff000c0cf00fc00c1
noncomputable def c2383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3f3fe30ccc0f03fb0fec0c803ec0f83fe
noncomputable def c2383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2383tl c2383tr
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2383t⟩
theorem c2383tl_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tl.values = true := by
  decide +kernel
theorem c2383tr_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383tr.values = true := by
  decide +kernel
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2383tl c2383tr (by decide +kernel) c2383tl_closed c2383tr_closed
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 5039513217
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fe003f8c0fe000f8c03203fc8c03e00ff400c103f0730f0000c030f003fc0c3fd
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fcfccf3c3fcfcc33f300f0c33c33cfcffcc0ff30ffcc303303ff8cffecc0cc300f
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 2) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 6317169217
noncomputable def c2385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340c1c304cc10cc333000c303030c0f30
noncomputable def c2385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c2c3340c20c3730d03370c2
noncomputable def c2385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2385tll c2385tlr
noncomputable def c2385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf3fe00cf03303fb0fec0f833eccf83fe
noncomputable def c2385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0fcc3cf0fc3cccf3ccccf3303cf00f
noncomputable def c2385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c2385trl c2385trr
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2385t⟩
theorem c2385tll_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tll.values = true := by
  decide +kernel
theorem c2385tlr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tlr.values = true := by
  decide +kernel
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2385tll c2385tlr (by decide +kernel) c2385tll_closed c2385tlr_closed
theorem c2385trl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trl.values = true := by
  decide +kernel
theorem c2385trr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385trr.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c2385trl c2385trr (by decide +kernel) c2385trl_closed c2385trr_closed
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 6317249217
noncomputable def c2386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cfc0ff00304cf000c00f0c3c03f0
noncomputable def c2386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30b3fd030b03dcf04fc100f43fd
noncomputable def c2386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c2386tll c2386tlr
noncomputable def c2386trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc033c0cc3fe00f80fec3fb3fe
noncomputable def c2386trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cfc03cc0f033cccf
noncomputable def c2386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c2386trl c2386trr
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2386t⟩
theorem c2386tll_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tll.values = true := by
  decide +kernel
theorem c2386tlr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tlr.values = true := by
  decide +kernel
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c2386tll c2386tlr (by decide +kernel) c2386tll_closed c2386tlr_closed
theorem c2386trl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trl.values = true := by
  decide +kernel
theorem c2386trr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386trr.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c2386trl c2386trr (by decide +kernel) c2386trl_closed c2386trr_closed
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 6317761237
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303c03e03fb03303043c100c00f00c30cc2
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 6317761257
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb03330cccc200c030c030403e
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 6317761337
noncomputable def c2389tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f8c033030f83fc2000f800fe0f30800c10c308030c000c00c3003c3033c2
noncomputable def c2389tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f0c03cc3f333fcc3c0f303cccf330fcccc333330cc3c330ccccccf3
noncomputable def c2389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2389tl c2389tr
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2389t⟩
theorem c2389tl_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tl.values = true := by
  decide +kernel
theorem c2389tr_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389tr.values = true := by
  decide +kernel
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 2) c2389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2389tl c2389tr (by decide +kernel) c2389tl_closed c2389tr_closed
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 6317761357
noncomputable def c2390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f80c3e003f83fc20f30833c2000f80f0200304030203c300030030c0030c0300430c2
noncomputable def c2390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0f03c330f33fccccf330fcc300f0fccc333333ccc3c330c0cccc3330cccc0f3
noncomputable def c2390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c2390tl c2390tr
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2390t⟩
theorem c2390tl_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tl.values = true := by
  decide +kernel
theorem c2390tr_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390tr.values = true := by
  decide +kernel
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 2) c2390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c2390tl c2390tr (by decide +kernel) c2390tl_closed c2390tr_closed
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 6317761377
noncomputable def c2391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f8c033030f83fc2000f800fe0f3080c020c3080f0c000c0030c0030433c2
noncomputable def c2391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f0c03cc3f333fcc3c0f303cccf330fcccc333330cc3c330ccccccf3
noncomputable def c2391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2391tl c2391tr
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c2391t⟩
theorem c2391tl_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tl.values = true := by
  decide +kernel
theorem c2391tr_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391tr.values = true := by
  decide +kernel
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 2) c2391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2391tl c2391tr (by decide +kernel) c2391tl_closed c2391tr_closed
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 6317761457
noncomputable def c2392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0fc3fb03e03fb033330b0c1330733c00c033c030403e
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2392t⟩
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  decide +kernel
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 6317761477
noncomputable def c2393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb03330cccc200c033c030403e
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2393t⟩
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  decide +kernel
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 6317761537
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf830c20cf083fc203cf000c1000c00cf000cf003c1
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3ccff30c03c330f303ccccf3033f8c0330c0ccc3f3
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 2) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
