import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def c568M : Machine 4 := unpackMachine4 16387909207
noncomputable def c568tllll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 13 0x1f5e8dc00247cf0a800000561828f402e1f5e89000243860302d2723000009160a24e248c00002458288568420000002010000000024586c38180000008f401b0e0624e2448000000080000000000000002000b49c4800000008007a15050000090e0600000140000245828
noncomputable def c568tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x85687d1f3c8f8a5a215a1f5860a3e29682d79858f8a8f744e215a15025123e01608568548f8a8f805824dbe1425123dd1382d798509448f744e215a15000002548e81c2d3800091646341ea4da800245918d0936f9000091f5e3c24dbe163e2a3dd138
noncomputable def c568tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 38452283374305611976) c568tllll c568tlllr
noncomputable def c568tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 13 0x24dbe4024a5857a082d79900929615e8201470fa3d2e0931d8051c3e0929824c761f5ea1824a60931d87d7a868f4b824c761f5e99424a5860998051c658f4b6182661ea4d5a2a3dd1c1887a9356448f747062070b55a2a3dd1c188051c6509296182661f5e9963d2d860998
noncomputable def c568tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x401b0e05005f5e85400243830157d7a15000000050040000000000081401000000161b0e05005ea4dfd123d2e0a301c2d7f8a8f4b828c1ea4d440024a60a302d79908f4b615e82070b5440024a60a301c2d7f448f4b828c1ea4dfe2a3d2e0a30
noncomputable def c568tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 42495475964438739464) c568tllrl c568tllrr
noncomputable def c568tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 8121495437913997704) c568tlll c568tllr
noncomputable def c568tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 13 0x1470a6093194f900051c4b824c653e5a1f5e8247cf120dd687d7a090e183724615a1b4000024e8a5051c2d091646513841470b40000249c591c2d270009163423470b49c0000088c49000000828f400c05615a0c400000040257a938900000223125ea4e24002458d08d
noncomputable def c568tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x798568448f807d545be15a22a3e01f5516f85680009527d545e615a0002549f5516f8568448f807d54615a1b63e2a3d612d051c2d09298276515f5ea4c00002625116f85680000207d425e615a0000081f50985686d09448f584b5f5ea4c24a609d945
noncomputable def c568tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 1472876665452225793) c568tlrll c568tlrlr
noncomputable def c568tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x7985683c8f8a5c7d5be15a20a3e2971f56f85680009445c7d5e615a000251171f56f85683c8f8a5c7d40014712d8609c995687d7a4b618272654001470a58609c995051c2d8f74707f565f5ea4e3dd1c1fd59687d7a29618272655f5ea4c24591945a9
noncomputable def c568tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x7a936f091f5e85905ea4dbca5857a1641687d7a4b824c65865f5ea4c7cf23dbe297d7a9361828f6f8a5ea4dbe2a3dd18a151c2d798a8f7462855ea4dbd123dd18a15051c2d8f4b82767f5f5ea4e3d2e09d9fd1c2d79448f7462855a1f5e8a609319619
noncomputable def c568tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 35026079841820176885) c568tlrrl c568tlrrr
noncomputable def c568tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 35026079979256542545) c568tlrl c568tlrr
noncomputable def c568tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 609759253) c568tll c568tlr
noncomputable def c568trlll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 13 0x163d006c703a687d7a090e0c24159ea4e2400000048269389230000000a02870b49c000000482600000509161b1c0e80000023d003018020000050000000a029e8541400000018027a936f4b615e8590470b5e52d857a164100000009160c06008b49c8c000000280a
noncomputable def c568trllr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x7d7a65092982664c81471963d2e0999321c2d510009168c469ea4d4400245a311a051c65092982664c80014712e09d8f8b66f8568000010423181470b42458d0e09e0000056182722e1ca15a1f4000000c88200051c2982763e2d9e615a000004108c6
noncomputable def c568trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 36166398700764571746) c568trlll c568trllr
noncomputable def c568trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x6f856800093a546d9e615a00024e951b62d798509445c4e68a4dbe163e297139a22d79858f8a5c4e68a4dbe163d2d85a17a2d79858f4b61685ea4dbe1424a585a17a85687d0000097a52a4dbe1400247da17a2d7985092961685ea4dbe1425117139a2
noncomputable def c568trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x85687d6182725a7aa15a1f425123dea027a937f8a8f748c7081470b63dd18959e685687d1f3c485a7a870b5fd123dd231c27a937f448f748c709e615a22a3d6151b6798568448f58546d9be15a22a3d6151b67d7a938f7462566f870b5fe2a3dd231c2
noncomputable def c568trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 32143775015138054582) c568trlrl c568trlrr
noncomputable def c568trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 36166603472085031218) c568trll c568trlr
noncomputable def c568trrll : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 13 0x2248c280000002403687d320000000900c0014280000002403687d7a4b827686938541418000000240327230a0000000900dea4dbd2d860a423e1c2d794b6182908f9ea4dbca5860a423e7d7a930916346a899ea4dbc247cf2423e1c2d79296182908f9a1f5e8a609da1a4e
noncomputable def c568trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x79854e0009448f5cdbe1538f23e2a3d736f8568000009311fda1f568247cf23d236f854e0009448f5ce4d4630000024a45b00051c0009162d1bde8dca80000247c3b0000060009161b0cc00001a0a3d006c332d518c0000092916c0014720a3d00b46f
noncomputable def c568trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 30117233169807725607) c568trrll c568trrlr
noncomputable def c568trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x52e4b61828f72da1f5692d860a3dcb7985688a8f4b6d61c0014b8a5860a3dcb687d5a2961828f72dbe15a1123d2db587798568448f4b6d61dbe15a00024a5b5876f854e828f8a8f5cde6153a0a3e2a3d737985680009296d61dbe15a22a3d2db587
noncomputable def c568trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 8 4 12 0x687d7a3c8f8a938fda1f5ea0a3e2a4e3f1c65668a8f4b6182de9959a2a3d2d860b687d7a000944938fde995980024a5860b1c6566448f4b6182e4dfe323e2a3d2dd3937f8c09448f4b74cb5fe323e2a3d2dd31c65660009296182de99599123d2d860b
noncomputable def c568trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 13113972100727385555) c568trrrl c568trrrr
noncomputable def c568trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 35025964290020097395) c568trrl c568trrr
noncomputable def c568tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 38452285840323111426) c568trl c568trr
noncomputable def c568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 8 8121648902592665153) c568tl c568tr
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 27 3 8 0x8f8a8f61828f09448f1f3c8f828f8a3c8f8a4b61822961828f4b820929828a8f74448f748f4b610929618a8f4b448f4b000944828f40091f3c00092900091f8f401b09161b00091600090e000009000000), (unpackWindows 26 3 8 0x7d7a937a93892d7985936f857a937f1c2d7f85687d687d7a1c2d797a936f7985686f85687d7a65051c657a93511c2d517d7a37051c2d1c2d279389232d272300051c7d7a157a1505000005000000), c568t⟩
theorem c568tllll_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tllll.values = true := by
  decide +kernel
theorem c568tlllr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlllr.values = true := by
  decide +kernel
theorem c568tlll_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 38452283374305611976) c568tllll c568tlllr (by decide +kernel) c568tllll_closed c568tlllr_closed
theorem c568tllrl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tllrl.values = true := by
  decide +kernel
theorem c568tllrr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tllrr.values = true := by
  decide +kernel
theorem c568tllr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 42495475964438739464) c568tllrl c568tllrr (by decide +kernel) c568tllrl_closed c568tllrr_closed
theorem c568tll_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 8121495437913997704) c568tlll c568tllr (by decide +kernel) c568tlll_closed c568tllr_closed
theorem c568tlrll_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlrll.values = true := by
  decide +kernel
theorem c568tlrlr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlrlr.values = true := by
  decide +kernel
theorem c568tlrl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 1472876665452225793) c568tlrll c568tlrlr (by decide +kernel) c568tlrll_closed c568tlrlr_closed
theorem c568tlrrl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlrrl.values = true := by
  decide +kernel
theorem c568tlrrr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlrrr.values = true := by
  decide +kernel
theorem c568tlrr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 35026079841820176885) c568tlrrl c568tlrrr (by decide +kernel) c568tlrrl_closed c568tlrrr_closed
theorem c568tlr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 35026079979256542545) c568tlrl c568tlrr (by decide +kernel) c568tlrl_closed c568tlrr_closed
theorem c568tl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 609759253) c568tll c568tlr (by decide +kernel) c568tll_closed c568tlr_closed
theorem c568trlll_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trlll.values = true := by
  decide +kernel
theorem c568trllr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trllr.values = true := by
  decide +kernel
theorem c568trll_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 36166398700764571746) c568trlll c568trllr (by decide +kernel) c568trlll_closed c568trllr_closed
theorem c568trlrl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trlrl.values = true := by
  decide +kernel
theorem c568trlrr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trlrr.values = true := by
  decide +kernel
theorem c568trlr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 32143775015138054582) c568trlrl c568trlrr (by decide +kernel) c568trlrl_closed c568trlrr_closed
theorem c568trl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 36166603472085031218) c568trll c568trlr (by decide +kernel) c568trll_closed c568trlr_closed
theorem c568trrll_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trrll.values = true := by
  decide +kernel
theorem c568trrlr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trrlr.values = true := by
  decide +kernel
theorem c568trrl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 30117233169807725607) c568trrll c568trrlr (by decide +kernel) c568trrll_closed c568trrlr_closed
theorem c568trrrl_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trrrl.values = true := by
  decide +kernel
theorem c568trrrr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trrrr.values = true := by
  decide +kernel
theorem c568trrr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 13113972100727385555) c568trrrl c568trrrr (by decide +kernel) c568trrrl_closed c568trrrr_closed
theorem c568trr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 35025964290020097395) c568trrl c568trrr (by decide +kernel) c568trrl_closed c568trrr_closed
theorem c568tr_closed : every (GhostNGram.checkLocal c568M c568S 2) c568tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 38452285840323111426) c568trl c568trr (by decide +kernel) c568trl_closed c568trr_closed
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 8 8121648902592665153) c568tl c568tr (by decide +kernel) c568tl_closed c568tr_closed
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 16419909207
noncomputable def c569tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xe853094294703a14ca50a51c2135f50a50a5000015451761a0e8530000947000001761760600005000258380000000000802135f000002000000096176062135f00250a50
noncomputable def c569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xe84d00009c7d3a134250a71f453a150a51c4d14e840009358453a15145cd61000000258405400005176101514e8d429451c00000000085010000185d8140453a100251c4d
noncomputable def c569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91959547204720) c569tll c569tlr
noncomputable def c569trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xe84d09451f5e3a134a5147d7853a10027133614e85429c4cd8000551471a3a0000176101808000500000e0a0053825147234014e29451c8d0000096101808e84d00001f26
noncomputable def c569trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x568a5145dcc014e0096215f0053945d8857c015a09451773005380000240c0006009617430001576173988014e0947238600538a51c8e18000651761743
noncomputable def c569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 22104362594) c569trl c569trr
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 255418102357117) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x5176002585d85c96175145ca51409451429400250a50a094280009000080000), (unpackWindows 5 3 6 0x53a100538e84d000140000), c569t⟩
theorem c569tll_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tll.values = true := by
  decide +kernel
theorem c569tlr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tlr.values = true := by
  decide +kernel
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91959547204720) c569tll c569tlr (by decide +kernel) c569tll_closed c569tlr_closed
theorem c569trl_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trl.values = true := by
  decide +kernel
theorem c569trr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569trr.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 2) c569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 22104362594) c569trl c569trr (by decide +kernel) c569trl_closed c569trr_closed
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 255418102357117) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 17664709207
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00b300200cc4030d30c343cc0cf30330c00000030c0033000031
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f30cfcc03300cccc333cc3083cc20f00b3c020c30b3cc2
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 18944709227
noncomputable def c571tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7ab800270d39878009b282ab800270d15cc0000c240000000040398c000010000009b56c600028009b28
noncomputable def c571tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x57300009f840000136915573004da4f400000022817ab89b56d00055012de6c53d404b79b00005ab6281
noncomputable def c571tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733943257920) c571tll c571tlr
noncomputable def c571trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab89b4a188aa7a6d555a7a9e9b5556b987800050a53d56ad9fc400026d2302000a0001428002a6d555a
noncomputable def c571trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7ab60025b6d4f50136dd72ab60025b6d5c80136acb0154000120f0f50000483000c04dab2c0550136dd7
noncomputable def c571tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2108332779618) c571trl c571trr
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22912133105) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26c9b540048000), (unpackWindows 10 3 5 0x1eae155c5731cc3dea7954f53d402a80028000), c571t⟩
theorem c571tll_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tll.values = true := by
  decide +kernel
theorem c571tlr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tlr.values = true := by
  decide +kernel
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733943257920) c571tll c571tlr (by decide +kernel) c571tll_closed c571tlr_closed
theorem c571trl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trl.values = true := by
  decide +kernel
theorem c571trr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571trr.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2108332779618) c571trl c571trr (by decide +kernel) c571trl_closed c571trr_closed
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22912133105) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 18944709287
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x264e302000a00014280004a32281015404b6d500000002281000004c9c56d5b0009b54adac0026d50002800992800000000400000265191855aa0026d52d6b0009b54
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15404cab1caaa80096cbb5ac0002a9caab0009ab7000c04ca2ed56a8000aa7b56c0002a9eb6a80004830154000120ed5a8000483b5aa000120eb6b0000aa7
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 711267658) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26499440048000), (unpackWindows 8 3 5 0xb5ad5b5ad5b155655aa02a80028000), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 711267658) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 18944709327
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f303cc030330cccc0030030c00000033000fc000cc0
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c20c0080c020f008030d000c40331030340002
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc033330ccf3333030cccc33000ccc033cc0cf3c33
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f300fccc3f30cff33f3cfccf30f3cf3cf3ff3
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 18944709367
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc080c020cc080f0d00cc4030d0c008cfcc30330c3cc0cf0000000c3000cc00ff000031
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfcc03f30cfccff330fcf33f3cffccccf3303cf30f300ccc3cc2300cf303303ccf3cf3
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 18944709387
noncomputable def c575tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc020c308030d000c403310c0080ccc30f300cc00000030c030330cfcc
noncomputable def c575tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cff3ff3cf3cf33f3300fc0f330fccc0333300cf30330cccf30f3
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c575t⟩
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  decide +kernel
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 18944709487
noncomputable def c576tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0fcfc3f0c0fc0c3f330fc033003cc00000030c0cc3033cc0
noncomputable def c576tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0083002030083c0200cc4030d3cff3f3fc000c4c30d
noncomputable def c576tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c576tll c576tlr
noncomputable def c576trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf3ff3ccc333cc3cff0f33c0cff0330f308c033cc0cc0333
noncomputable def c576trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3ff30fffc3ff3cff30cfcf33fcc0fcf03ffc0fff33f
noncomputable def c576tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c576trl c576trr
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c576t⟩
theorem c576tll_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tll.values = true := by
  decide +kernel
theorem c576tlr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tlr.values = true := by
  decide +kernel
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c576tll c576tlr (by decide +kernel) c576tll_closed c576tlr_closed
theorem c576trl_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trl.values = true := by
  decide +kernel
theorem c576trr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576trr.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 2) c576tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c576trl c576trr (by decide +kernel) c576trl_closed c576trr_closed
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 2) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 18944709527
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0d0c008033133ff0003100c343fc0303f00cc00000030c00cf00c3fc
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cff3ff3cf3cf33f3300fc033303cccc0330c3083cc2cc0cf30f3
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 18944709587
noncomputable def c578tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fccf3000fc0303f00cc00000030c0cc3003cc0
noncomputable def c578tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffc3cff3f3fc03ff033fc3c3f3f0fc30ff333fc
noncomputable def c578tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209148) c578tlll c578tllr
noncomputable def c578tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c2030083c02cf008c30d00cc40f3100c343002
noncomputable def c578tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f3fc0cc033330ccf30330cf083fc2300ccf033
noncomputable def c578tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c578tlrl c578tlrr
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c578tll c578tlr
noncomputable def c578trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff3ccfcc0ff30ffcffcf3fc3cf3cf33f3cc33f3
noncomputable def c578trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff3ccfff33f303fcc33fcc0fcf03ffc0ff333f
noncomputable def c578trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c578trll c578trlr
noncomputable def c578trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3ff3f3fffcff00ffc3cff3c3fff0ff333ff3cff
noncomputable def c578trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffc0fffccffcf3fffcffccfff
noncomputable def c578trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13311) c578trrl c578trrr
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209151) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 6 3 2 0xfcfcc3300), c578t⟩
theorem c578tlll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlll.values = true := by
  decide +kernel
theorem c578tllr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tllr.values = true := by
  decide +kernel
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209148) c578tlll c578tllr (by decide +kernel) c578tlll_closed c578tllr_closed
theorem c578tlrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrl.values = true := by
  decide +kernel
theorem c578tlrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrr.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c578tlrl c578tlrr (by decide +kernel) c578tlrl_closed c578tlrr_closed
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trll.values = true := by
  decide +kernel
theorem c578trlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trlr.values = true := by
  decide +kernel
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c578trll c578trlr (by decide +kernel) c578trll_closed c578trlr_closed
theorem c578trrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrl.values = true := by
  decide +kernel
theorem c578trrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrr.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13311) c578trrl c578trrr (by decide +kernel) c578trrl_closed c578trrr_closed
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209151) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 21504709207
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02330830d0008c023f0003100000c03300331
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f300cf0330ccf3f3
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 22813509207
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40310cc43c000000c03300fc0
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08f023308c020c340cd0008302
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333cccc033fc3bcceff3b033
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffcf3fc3fcc3f0fcf3f3c0ff33f
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 22819909207
noncomputable def c581tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00c303fc003cc03f300fc0003c000000030003c000fc00
noncomputable def c581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00d0f0343cf100034300d000c40331033003cc0ff30030f1
noncomputable def c581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258240) c581tll c581tlr
noncomputable def c581trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e3c0f830c20f308003e0c0080c0200c34f30d000083c02
noncomputable def c581trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f30cfc033330cccc03f300cc0c333f0f8f33e000cccc33
noncomputable def c581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c581trl c581trr
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64525) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c581t⟩
theorem c581tll_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tll.values = true := by
  decide +kernel
theorem c581tlr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tlr.values = true := by
  decide +kernel
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258240) c581tll c581tlr (by decide +kernel) c581tll_closed c581tlr_closed
theorem c581trl_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trl.values = true := by
  decide +kernel
theorem c581trr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581trr.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 2) c581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c581trl c581trr (by decide +kernel) c581trl_closed c581trr_closed
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 2) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64525) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 22845509207
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40310cc43c000000c03300fc0
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f08f023308c020c343cd0008302
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc333cccc033fcfbcfefffb033
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcfff33f0fcf3f3c0ff0ff
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 24064709207
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02330830d0008c023f0003100000c03300331
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f300cf0330ccf3f3
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 25344709227
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc020c3400200c40cc0f3033100303c03f000c00000300330030c
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ff3f33fcf33fc3cc333cccc0333308fc2c0cccf3
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 25344709247
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0230083020f3430d033400200c4fc00f30cc000000c00f00331
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffccff0ff3fcc3f3cfcf03fc3cf33303cf0333f080330ccccf3
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 25344709287
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc2300830d0008f0200c4fc00f30cc000000c00f00331
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff03fccff0ffcfcccf30fcf333c0cc333c3ccff3
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 25344709327
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0233080020cc430d3008fc00f300c000003003300031
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3fcf03fccff0f333cc33300cf033cccf3f3
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 25344709347
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc20c3400230083cc00c4cc000000c03f00331
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3fcf03fccff0f333cc33300cf033cccf3f3
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 25344709367
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08cc2300830d000830200c4fc00f30cc000000c00f00331
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ff3f33fcf33f33cc0f3c3cc33300cf033cccc3f3
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 25344709387
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c08cc20c3400230083cc00c4cc000000c03f00331
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3fcf03fccff0f333cc33300cf033cccf3f3
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 25344709487
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333308fc2300830d0008f0200c4fc00ff0cc000000c00f00331
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffcfff33ff33fc3fc3ff3fcc3f3cfcf0f30ccf33333cf03f
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 25344709527
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0233080020cc430d3008fc00ff0cc000000c00f00031
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff3fcf03fccff0f333cc33300cf033cccf3f3
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 25344709567
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc233083c2300830d0008f0200c4fc00ff0cc000000c00f00331
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff03fccff0ffcfcccf30fcf333c0cc333c3ccff3
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 25344709587
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0233080020cc430d3008fc00ff0cc000000c00f00031
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fcfccff3ccff0f333cc33300cf033cccc3f3
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part053
