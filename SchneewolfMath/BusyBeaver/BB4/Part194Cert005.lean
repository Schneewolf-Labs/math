import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c450M : Machine 4 := unpackMachine4 20542735577
noncomputable def c450tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x74d00d9a573c6ffe000037d900000863acd1c0072a18cf243001ca6693c90c1d34258635cf000006693c3000072800002433d9d0000003000000000000c0074d0000003000000218cf0c03ff6c0000090c
noncomputable def c450tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3ff749618f3944dbe800d9c6907dfa8e58718c4dbea3961c633d77a8e58718cffdd03663ce51dff886396f84dffe218e5be137ff866396f846ffe198e5be11dff866396f846ffe218e5be13d77a0036718c
noncomputable def c450tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 527731221651300) c450tlll c450tllr
noncomputable def c450tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x7a4f0ca150074c0000409400070000ca150000233c314040000a4f0c5010001e33c32857ff5d863961fc007de18e587f001f7663961fc1d36d98e587f3ff5d663961fc1d36e18e587f000000000c501
noncomputable def c450tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x37ffd663974bd6fff618e5d2f5bffd663974bd6fff40003b1f5dffd0000ec7d77ff598e5d2f7ff670000d9411d36e5863e9740007863ad4350074e18cf409401d36693d0250074c0003650474db0d9a7a5d
noncomputable def c450tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1125242776850469) c450tlrl c450tlrr
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2012562912172) c450tll c450tlr
noncomputable def c450trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x8eb347020001c00094ca8000000314702ffd765863eb3401f79618facd00000f0c51c0bd77f8e5878c51f7fe3961e317d77f003678c5dfff618e5d2f536ff003678c54dbfe3961e317ff5d0d98facd
noncomputable def c450trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x37ffd0036639e6fff400099ec9bffd0036639e77ff639618ddb7ffd8e58637677ff400d98e780007863cf7520074e39618db801d36695db420001e93c94ca801d38635db420001c00d9a539bffd8e586376
noncomputable def c450trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32429462314) c450trll c450trlr
noncomputable def c450trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3d77f8e5bfde21f7fe396ff78bd77f0037fde20001e39618f7936ff0037fde24dbfe396ff789bffd863cddd277ff618f37749dffd663cddd2dfff400099ec9bffd663cddd2dfff598f3774b7ffd863cddd2
noncomputable def c450trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x3d77f9618e5f71f7fe586397dc7dff0d98e5f74dbfc366397dfd77f0d98e5f74dbfe586397dc00009618cf1f0000036693c7fff5d961c7feaffd743671ffa874db961c7fea007de5871ffa800079618eb4f
noncomputable def c450trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128484175020010) c450trrl c450trrr
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 527752696588210) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 527754948342973) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x863ac36698639598e59618c36638e58400d96693e18cfa4f0e33c30000c0000), (unpackWindows 13 3 6 0x7dfff5dfd36ffdfff5dffd6fff401f7ffd9fff5d1d36c01d30001c0000), c450t⟩
theorem c450tlll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlll.values = true := by
  decide +kernel
theorem c450tllr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tllr.values = true := by
  decide +kernel
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 527731221651300) c450tlll c450tllr (by decide +kernel) c450tlll_closed c450tllr_closed
theorem c450tlrl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlrl.values = true := by
  decide +kernel
theorem c450tlrr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlrr.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1125242776850469) c450tlrl c450tlrr (by decide +kernel) c450tlrl_closed c450tlrr_closed
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2012562912172) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trll.values = true := by
  decide +kernel
theorem c450trlr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trlr.values = true := by
  decide +kernel
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32429462314) c450trll c450trlr (by decide +kernel) c450trll_closed c450trlr_closed
theorem c450trrl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trrl.values = true := by
  decide +kernel
theorem c450trrr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trrr.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128484175020010) c450trrl c450trrr (by decide +kernel) c450trrl_closed c450trrr_closed
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 527752696588210) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 527754948342973) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 21822735577
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc33ff003fc30ff3c3fcf00f0c0fc000c3c030300f3c0fc
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cd3cf3430cd3c337f0cd03fc4f00d003c4f0f1fc3c7f00d
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f2fcfcbf0f200fc833f2fff3430f203f343fcd3ff34f0f2
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cff8f3fe0ffc8fff2fffcbf3fe
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 23102735577
noncomputable def c452tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x74996e3c4be66d995b074835637cbe655995b2da196e364ae655995b2b99b6656cbe60035d52d8000090cae60035d51d380003000000000c011380003001ca0002432da0356364
noncomputable def c452tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xb6f65b9a36bb5566895b6f0d59a36fb400e05d1eb0d59a347ad96e68db5d00354e401dbc52351d100354e6d74000e250070032854744000e2500755f48d6bb400e05d
noncomputable def c452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 50433) c452tll c452tlr
noncomputable def c452trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x2dbc35ed9abed00976087ac35ed9abed0d565d801db8eb4aaed0d565dabb4025d820070d57d1800313470200700944a8000314702aed6d9a256fb5b668950007cd1c0801d58eb4a
noncomputable def c452trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0x1eb6d96ededbdb65bb71eb5596edc00157cd1f0006f1347edbd565bb7aed65b66fafb5b8efa200765bc6bafb558efa2b6f665b66abb558efa2aed6e3be8afb596d9be
noncomputable def c452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 32977284506) c452trl c452trr
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 204905801877) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0x6f155f65b6d95590d5003000), (unpackWindows 8 2 6 0xb6fbedaed1ebb5d1d1007000), c452t⟩
theorem c452tll_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tll.values = true := by
  decide +kernel
theorem c452tlr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tlr.values = true := by
  decide +kernel
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 50433) c452tll c452tlr (by decide +kernel) c452tll_closed c452tlr_closed
theorem c452trl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trl.values = true := by
  decide +kernel
theorem c452trr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452trr.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 32977284506) c452trl c452trr (by decide +kernel) c452trl_closed c452trr_closed
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 204905801877) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 65935597
noncomputable def c453t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xfc8cc303c4030c0f0ccd
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  decide +kernel
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 129935597
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30cff20fcb3f2ffcb00d33340f100c303cc3c7ccd
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 213135597
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc30fc800ec0380f1033403c00c0c30c0f0ccd
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 222735597
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f200fcb30cdcc03430cd300c800f10c3c4c03c000c0c030cc0c730f1
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c3cc30c3f03ccc0c0f03cfc0c3003cc00c03ce30038c0ce30f383303
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 229135597
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc0f00f100c0c3000f30f1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3030f0c3330c03ecfc8ff2ffcb03e
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 245135597
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0c3fecff8cc3c0f80fe0f34fcd0fcb0fe
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 254735597
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fcb03e03c4030c0f0ccd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 1537935597
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc3c03fff2cfc8ff2330cccdf3340f100c303cc3c43f2
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 5377935597
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30f00f000cff2ffc8cc30fc8ccdf3340f100c303cc3c73f2
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 7937935597
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00f0fc80c3330c0f1033403c00c0c30c0f0ccd
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 11777935597
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbccd0fcb0f100c303c03c4ccd
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03ccc3f30cc03ffc8003c00fc03
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 14337935597
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdc0f00f100c0c3000f30f1
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f330fcc300fc0c3cfc8ff2ffcb0c3
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 18177935597
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc3f30f003ffc8003300f3f2f3343f2c3c4030c0f00f13334ff2
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 20737935597
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff330c3c30f34fcd0fc8fc3
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 24577935597
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x303f0fc8cc303c4030c0f0ccd
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 385935597
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cccd0fc80c30cf333c00c0330c0f00f1
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 449935597
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc33f3430d33343f203c70fccff03f000c00f0c0f03f1
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 533135597
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c3f20c380f100c303cccf0ccd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 542735597
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc303383f20c380033334f3103c733c00c303c30c4032
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 558735597
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcc30fc833e03c4030c0f0ccd
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 565135597
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cfc30fc8ccd3f3433e03c70fccff303c00c00f0ccf03f1
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 574735597
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c4cf13fc70fc00c303cccf33fc
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ccc30f0c3fe0cc83f20cf80c3
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1857935597
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c30f0fc8ccd3f34cc303c70fccff03f000c00f0c0f03f1
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 3137935597
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f0fc8cc303c4030c0f0ccd
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 5697935597
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30c3c0030c0c0c303c4ccd00c303cccf03f2
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 8257935597
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f2330c0f100c303cccf0ccd
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 12097935597
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0fc8003330c0f100c303cccf0ccd
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 14657935597
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fc0ff33fcc0f333c00c0cf03fc00fc
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330c3c33f0c0030f34fcd0fc8303
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 18497935597
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x33f0fc8cc303c4030c0f0ccd
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 21057935597
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c33f0fc8ccd3f34cc303c70fccff303c00c00f0ccf03f1
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 22337935597
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3f2330c0f100c303cccf0ccd
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 24897935597
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc30cfc0030c0c0c303c4ccd00c303cccf03f2
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1985935597
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f233cc0f100c303cf0f0ccd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 3265935597
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcf3333fff2cfc8ff233cfccdc034ccd03c4030c0f3c3cc3c43f2
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 5825935597
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccd0fcb0cdc3c40cd3334c3cf0f003c00c0c30c0f00f1
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf003f00fc33f0f333cc0333fcbff203cfcf3
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 8385935597
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccf3033c3f203c4ccd03ccf3c0cf333c30f00300cc303cf0f3f3c
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 9665935597
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcc3f3cfccff303c00c00f00fc3c3c
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33ccff3333cfcd0fc430d33343f2
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 12225935597
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00f303c30f0cf000c0c303cc0ff0
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc33f3cfc0ff00fcccf0f3cfcf30fc
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3333f343f200ccccdfff00f103343cd
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3c30f33cc3f33fcc0cf
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 14785935597
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3f233cc0f100c303cf0f0ccd
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 18625935597
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3cfc3333cfc3ff3340f1333703c00c3c30f0f03f2
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 21185935597
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fcf0f30fc00c03f0c0f0cfc
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcff333fc3ff0fc8cf30fc4ccd3f343f3
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 22465935597
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3cfc0ff33fc03f30fc00c303cf0f0cfc
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f33fcccff3f343f20fc4ccd0f34cf3
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 25025935597
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f33fc3ff30fc00c303cf0f0cfc
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3fcccff0ffccf33334fcd0fc83f3
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 789135597
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1033c4cf3c300f00f3c003c7c3f033fc00f30000c3c03030fc3cff0
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf30f3cc3fce0cf380fce0c3cc30cd0f3343f0d3ffc4f00d3fc3403f2
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 869135597
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc3f2f0f8cf303c4ccd00c3c30c0f3ccd
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 6017935597
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccc33ffcb033f0cf3f2f3343f2c3c4030c0f00f13334ff2
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 8577935597
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf0fc8cf3f03f33c03c703c00c033030f0ccd
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 12417935597
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf3f0cccf3003c3f200cc0f100c303c3334c33
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 14977935597
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc3f233cfcf303c4ccd00c3c30c0f3ccd
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 18817935597
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff0cccf3f3ccccd00c303c03c43f2
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 21377935597
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1cff0ffc03c70fc00c03f0c0f0cfc
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcff33f343f233cfc3f
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 22657935597
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8cf303c4030c0f0ccd
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 25217935597
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccd3f373fc00c303cc3f00f1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fccff3f0ffcff
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 1025935597
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccff30fc8ccd3f34cf303c43fccff303c00c03f0c3f03f1
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 1089935597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff333cc3f33f34ccd0f343f203c43fccff00fc00c303cc3f03f1
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 1173135597
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc3f23334fcd0f3b0fccff303c00c0330ccf00f1
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 1182735597
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c733cc3f33fcc3c33f000c3030ccc303c
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3ce0ccccf33f340f23034f0d33343f2
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 1205135597
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fcc3f23334fcd0ffb3fc03c703c00c03f0c3f03f1
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 1214735597
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30fc83fe33cc0f133370fc00c303ccff0fcd
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 2497935597
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc3cf33ccfcd0fc83f303c43fccff00fc00c303cc3f0ccd
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 3777935597
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0ff33fc03c40fc00c003cc0f30fc
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f33fcc0f30f34fcd0fc8cf3
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 6337935597
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c3f303cccf33fcc3f23334fcdcff0030c0f30fc03c4033
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 8897935597
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30f3c3f23334fcd33cf0fccff303c00c0330ccf00f1
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 12737935597
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0fccff303cc3f20ccccf333373fc03c733c00c303cc3f0fcd
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 15297935597
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3f233cc0f100c303c33f0ccd
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 16577935597
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3ff0fc8cf303c4030c0f0ccd
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 19137935597
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff33cc3f2f0cc0f100c303c3337cf3
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 21697935597
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff30ffc3f23334fcd33cf3fc03c703c00c03f0c3f03f1
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 22977935597
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3ff3f343f233cc0f10fc70fc00c303ccff0ccd
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 24257935597
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff30ffcfcd0fc8cf3cff00f100c303cc3f0ccd
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 25537935597
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcc3ff0fc8cf30fcc0f133370fc00c303ccff0fcd
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 5151217
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b3f23fcbff23337ccd00c00f1c3c43f2
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 78751217
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3f23fcbff23337ccd00c00f1c3c43f2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 1422751217
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf33703203c70f100c003130c4c0d
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033b0ce000fff20fcb3f23fcb00e
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 14222751217
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33703203370cd33340f1c3c403100c0c3030c4c0d
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff00e033b0ce3fcbff2c3c83f2cfc800e
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 1486751217
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0ce000f00e3fcbff203383f2f334032c3c403030c40f133373f2
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 14286751217
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03c70f100c0c3030c40cd
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce000c00ecfc8ff2ffcb00e
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 270751217
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e000f3f23fcbff23337ccd00c00f1c3c43f2
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 11918751217
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c0303c0c0f00033303803cec300c03f20c3c430cd330c00030300c00c30003c4c00e
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 2) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 24718751217
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cd0c3c40cf10f3c4cf30000c0c03003cc000f1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00f0f03c3003fc03ce00fc8c00e33c3b0003
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 2) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 2) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 1742751217
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f2f034ccdf3340f1c3c703100c003130c4c0d
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f00e033b0cecfc8ff233cbcf20fcbff2
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 14542751217
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf337032c337c0d0334ccdc3c4c3103c403100c0c30c0c4c0d
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300fc0ce003b00ec33b3f23fcbcf2c3c8cf20fcbff2
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 1806751217
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cbccd00cb0f100c0c3103c4ccd
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0ce000f00ecfc8ff2ffc80ce
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 1) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 14606751217
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0cd3337ccd03c70f100c0c3030c40cd
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec338003ffc800e0fcb3f23fcb00e
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 1870751217
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc000cc0030c00c03f2000c000f10c334c00e
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 2) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 8270751217
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc000cc0030c00c03f2000c000f10c334c00e
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 2) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 14670751217
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb0cd3337ccd03c70f100c0c30f0c00cd
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc0300ff03f000f003ffc800ec038c03
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 21070751217
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f20cf343fcd0ffc433f103fc430cd003c40ff033fc0c0f0000c000f030fc003f1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30fffc0ffc0fffc03fc003fc00fc03ff3000ccfcec000cc3ce30038c0ce03f383003
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 718751217
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33003b00e3fc83f2cfcbff233340cdc3340f100c0c30c3c7ccd
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 2062751217
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc338033c038ff2ffc80ce0fc8ccdf3340f100c0c31c3c73f2
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 14862751217
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03370cd33340f100c0c3030c70f1
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f033b0ce00cc00ecfc8ff2ffcb00e
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 2126751217
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fcce00cf00e3fcbff233383f2f334c32c3c4030f0c40f133373f2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 14926751217
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0cd3337ccd03c70f100c0c30f0c40cd
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bcce00cc00ecfc8ff2ffcb00e
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 910751217
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0cf00e3fcbff200cfccd0fcb0f100c00f133373f2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 12558751217
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccd0ffc430cd00fc4cff0003c433f10f3c00cf0333c0c0f0000c000f00c3c0c3f0
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f380fce0333800ce30338ccce30c38c00e3303803f20cf343fcd03fc8cf0e
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33cf03f333ccc0f33c3ccf00f3c0ccf0c33330ccc033000cf0033030ccc333
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3f0fcf00f3f00cfc333f03cf03c3c030fc0c3c0c0f0003f000fc303f0f0f
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 25358751217
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303380ff2300383fcd0cf340fcd00fc80ff1003c433f103fc00030303c033f00ffc030cd
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fff03ff03fff00ffc00fc00ff00ffc0ff300fccc3f3c00ccc3ce03f38cfce303cccff3
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 2) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 2) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 1102751217
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cf3f23fcbff23337ccd00c00f1c3c43f2
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 2446751217
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23337ccdc0cb0f100c0c3103c4c0d
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf033b0ce00cfff20fcb3f23fcb00e
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 15246751217
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdc0c80cdc334ccd03c70f100c0c3030c4c0d
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300ff00e033b0ce3fcbff2c3c83f2cfc800e
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 8910751217
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300383ccd00fc80cf1000c00f30003c430cd
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3ccff30ffcc33f3c00ccc0f3c0fcf0ff3
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 21710751217
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc80ff20cf343ff10c3343fcd0cfc4cff0003c4c3f0000c0c0f003fc00ff1
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfffc3ffc03ffc00ff00ffc0fff0033303cc0fce30338c3ce33f3833f3
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 21151217
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0383f200380cd00c0c3003c4ccd
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 94751217
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc40f133c43f1c3c03f000c303003c33f0
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cf38c030c0f0ce3f343f2c0383ce
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 158751217
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f2f33703233cb0f1f034c3100c303103c4ccd
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fc030c0f303033b0ce3fcbff2c038c03
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 222751217
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcbccdc0c80f2c3c4c0d00c0c3103c4ccd
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf03fc0fc030c0f303033b0ce3fcbff2c038c03
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 286751217
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03000fff2c03b003cfcbccd0fcb0f100c00f13334ff2
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 414751237
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fcb00e03c40300030ccd
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 414751257
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc034330d003c40331c0cc4300dc00c4cc0c000c4c00c000c0000c030333031
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc0c300330038c0cecc00c0cf2333c800f20c334c032303c803f2
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 414751277
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8ff13334fcd3cc40f100c000c30c4cf1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3ce300c303033b0ce0fcb00ecc383ce
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 414751297
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f00e000cccd00c000c03c43f2
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 414751337
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fcb00e03c40300030ccd
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 414751357
noncomputable def c564tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc73c31cccc40031000c0000c030333031
noncomputable def c564tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3343c0d0c3373ff1cc3c73cf1ccfc4300d
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c564tll c564tlr
noncomputable def c564trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c38c00e3303800f2330c8c33233cc803f2
noncomputable def c564trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0c3c030cc0ccfce30338ccce30f383003
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c564t⟩
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tll.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlr.values = true := by
  decide +kernel
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trl.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trr.values = true := by
  decide +kernel
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 414751377
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc030c0f30e0fcb00e03380f13334c3100c000c3cc4032
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 414751397
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300f00e000cccd00c000c03c43f2
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 414751437
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300c3f2003b00e03c40cd00c0c3000f0ccd
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 414751457
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c303c03b30e03380f13334c3100c003c3cc43f2
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 414751497
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fcb00e03c403000f0ccd
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 414751537
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cf03c33b00ecc3b3ce3f343f1333403c00c00f003c43f2
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 414751557
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc030fcb00e03c403000f0ccd
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 414751577
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c73331cfcc73031000c0003c030f33c31
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c830cd0f334300dcf3c733f1cffc43c0d
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c572tll c572tlr
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c3c030cc0ccfce33338c3ce0c00ccf0e33038c30e00fc8c33233cc800f230038c0ce
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 414751597
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f00ecc38c0303c4ccd00c033000f03f2
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 478751217
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f1cc3c73f31cccc43f31003c43c31cf0c73031000c03031030c43331
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3340032030343c0d0c3373ff10003733f1cf3c433f10ffc4300d
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf0e00338cc0e00fc8c00e30c380f3233cc80332030c8cc3230cc800f2
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f030f00c03030cc0c0fce33f3803ce03338ccce30f383003
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 542751217
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300c303033b00ecc380030fc8ccd00c8f3100c0c3103c400e
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 8286751217
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfc038c03333403003c43f2
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 21086751217
noncomputable def c577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0c03fcf3b30ec338c030fc8ccd3f340f100c00f00fc700e
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  decide +kernel
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 734751217
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc330fcb00e03c4030f0c0ccd
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 8478751217
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc330c3f00ecc38cce03c4ccd00c3c31fcc43f2
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 21278751217
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f343f1ffc4ccdfcc40f100c00f0f0c7cf1
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f38c333cccccec03b30ec33b3ce
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 926751217
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c33c038c33333403003c43f2
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 1054751237
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc3f2c0380f100c000c0330ccd
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 1054751257
noncomputable def c583tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30310f3333cccc3330c0cc03330cccc003303cf0cf3c30cf0000c00cf0333c300cc
noncomputable def c583tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f100fc703f10f3c430f1cc3c73cf1003c43f31cfcc433310f0c73c31cccc700f1
noncomputable def c583tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c583tlll c583tllr
noncomputable def c583tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330dc0c34c30dcf0370c0d0f034030dcc037000d0c0373ff1ccfc43ff1000340c0d
noncomputable def c583tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3733cdc0f373ccd00f34c3cdcc3373f0d0c334cf0d03c370f0d0fc343ccd
noncomputable def c583tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209677) c583tlrl c583tlrr
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c583tll c583tlr
noncomputable def c583trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf2c03c8c0f233cc8c33203cc800f2330c8c032030c8ffcd0ff373fcd000c80332
noncomputable def c583trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c3800ce3303b3ff230038c30e33fc80ff2c3fcb03f2333c803f230fc83ff2
noncomputable def c583trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c583trll c583trlr
noncomputable def c583trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303333f3bcfce03f38c3cef0f3b0fce00f38cccef33380cce3033bc0cec333b03ce
noncomputable def c583trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcccff3333ccc0f33c3ccc3f33cccccc3330cccc03330f0cf3c33c0cccf333
noncomputable def c583trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c583trrl c583trrr
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c583t⟩
theorem c583tlll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlll.values = true := by
  decide +kernel
theorem c583tllr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tllr.values = true := by
  decide +kernel
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c583tlll c583tllr (by decide +kernel) c583tlll_closed c583tllr_closed
theorem c583tlrl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlrl.values = true := by
  decide +kernel
theorem c583tlrr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlrr.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209677) c583tlrl c583tlrr (by decide +kernel) c583tlrl_closed c583tlrr_closed
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trll_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trll.values = true := by
  decide +kernel
theorem c583trlr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trlr.values = true := by
  decide +kernel
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c583trll c583trlr (by decide +kernel) c583trll_closed c583trlr_closed
theorem c583trrl_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trrl.values = true := by
  decide +kernel
theorem c583trrr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trrr.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c583trrl c583trrr (by decide +kernel) c583trrl_closed c583trrr_closed
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 2) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 2) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 1054751277
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ccd3f340f100c00f003303f1
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc03330cf0cec03830ecc3b3ce
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 1054751337
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330fcb00ecc380f100c03300330ccd
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
