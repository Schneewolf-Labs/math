import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part110
noncomputable def c356M : Machine 4 := unpackMachine4 712697377
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03070c013300400c100004c001000c0f0303c0300c01
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cc000e0c0383033c00c80332c0c3430cd000cb0332
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 712697437
noncomputable def c357tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eb5806e9b8856e000e6e16b5806e9b8bad6000e6e215b800058c5ad6000e6e2b7580039b8bad60001632b7580001805ad600016316b58000180000000006008748000180bad60000602b75800058c
noncomputable def c357tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856f373a6e16b58e6e9b8bad7373a6e215bb9ce9b85ad7373a6e2b75cdce9b8bad6e73a6e215b8dce9b85ad6e73a6e2eb58dce9b8856e01ba6e16b58dce9b8add6373a6e2b75b9ce9b8
noncomputable def c357tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986479118776) c357tllll c357tlllr
noncomputable def c357tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadd601ce6e215b80739b85ad601ce6e2b75ce6e9b8856f39ba6e2eb580739b85ad739ba6e2b75ba6e9b8856ee9ba6e16b5ba6e9b8add639ba6e215b8e6e9b8bad6e9ba6e2eb5ce6e9b8
noncomputable def c357tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbad639ce6e2b758e739b8856f374e6e2eb5cdd39b8add7374e6e16b58e739b8856ee74e6e2eb5b9d39b8add6e74e6e215b8dd39b8bad6374e6e2b758dd39b85ad6e74e6e16b5cdd39b8
noncomputable def c357tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560564021688) c357tllrl c357tllrr
noncomputable def c357tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3209832098232) c357tlll c357tllr
noncomputable def c357tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5ad601b9732eb5806e5ccadd6000d7316b580035ccbad6000d73215b80035ccadd739ce6e16b5ce739b8bad739ce6e2b75ba739b85ad6e9ce6e2eb5ba739b8856ee9ce6e215bce739b8
noncomputable def c357tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856f37397316b58e6e5ccbad7373973215bb9ce5cc5ad73739732b75cdce5ccbad6e73973215b8dce5cc5ad6e739732eb58dce5cc856e01b97316b58dce5ccadd63739732b75b9ce5cc
noncomputable def c357tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986479117772) c357tlrll c357tlrlr
noncomputable def c357tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadd601cd73215b80735cc5ad601cd732b75ce6e5cc856f39b9732eb580735cc5ad739b9732b75ba6e5cc856ee9b97316b5ba6e5ccadd639b973215b8e6e5ccbad6e9b9732eb5ce6e5cc
noncomputable def c357tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbad639cd732b758e735cc856f374d732eb5cdd35ccadd7374d7316b58e735cc856ee74d732eb5b9d35ccadd6e74d73215b8dd35ccbad6374d732b758dd35cc5ad6e74d7316b5cdd35cc
noncomputable def c357tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560564020684) c357tlrrl c357tlrrr
noncomputable def c357tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3209832097228) c357tlrl c357tlrr
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292319730104) c357tll c357tlr
noncomputable def c357trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eb5800372d610e000f4956b5800372d01183d6204404600002010000000c8048c2007ac1dadd739cd7316b5ce735ccbad739cd732b75ba735cc5ad6e9cd732eb5ba735cc856ee9cd73215bce735cc
noncomputable def c357trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856ee739cb56b5cdce72dbad6e739cb615b8dce72d5ad6e739cb6b75b9ce72dbad63739cb615b806e72d5ad63739cb6eb5806e72d856e000dcb56b5806e72dadd601b9cb6b758dce72d
noncomputable def c357trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986478679853) c357trlll c357trllr
noncomputable def c357trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadd739b9cb615bce6e72d5ad739b9cb6b75ba6e72d856ee9b9cb6eb5ce6e72d5ad6e9b9cb6b758e6e72d856e39b9cb56b58e6e72dadd73739cb615bcdce72dbad639b9cb6eb5ba6e72d
noncomputable def c357trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbad7374dcb6b75cdd372d856ee74dcb6eb5b9d372dadd6e74dcb56b5cdd372d856e374dcb6eb58dd372dadd6374dcb615b807372dbad601cdcb6b75807372d5ad6374dcb56b5b9d372d
noncomputable def c357trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1560549996333) c357trlrl c357trlrr
noncomputable def c357trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3209898551085) c357trll c357trlr
noncomputable def c357trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x118ed621040464f58841add739cdcb56b5ce7372dbad739cdcb615bce7372dadd6e9cdcb56b5ba7372dbad6e9cdcb6b758e7372d5ad639cdcb6eb58e7372d856e39cdcb615bba7372d
noncomputable def c357trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x642a01cf57590a8dd3d5d642ae9bb57590acdced5d642a39bb57590ace6ed5d642a373b5748c84e7ac55642a01bb5748c80e7ac552320e76b1548c84ddac552320e9eb15590ab9ced5d
noncomputable def c357trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 603457432661) c357trrll c357trrlr
noncomputable def c357trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x232139eab898438000483232039eab888c839daae22321376ab888c83a7aae2232001eab888c200003820008000183990aba73d5d642b374f57590a8e73d5d642b39cf5748c80ddaae2
noncomputable def c357trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x642ae9cefad90ace73beb642b374efad90a8dd3beb642ae74efad90a8e73beb642b39bafad90a8e6ebeb642ae9bafad90ab9cebeb642a01bafad90a8dcebeb642b373afad90a8073beb
noncomputable def c357trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720805506027) c357trrrl c357trrrr
noncomputable def c357trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720866127197) c357trrl c357trrr
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292386182957) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292319729100) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 23 3 5 0x139e9d3d0e7a9bb4e7686ed007a9ce6e9cc739cdd373a6374c039ce6e74dc39ba6e739ce1b9c01b80018000), (unpackWindows 11 3 5 0x10add90a919001195baeeb5ad6b610e46100020000), c357t⟩
theorem c357tllll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tllll.values = true := by
  decide +kernel
theorem c357tlllr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlllr.values = true := by
  decide +kernel
theorem c357tlll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986479118776) c357tllll c357tlllr (by decide +kernel) c357tllll_closed c357tlllr_closed
theorem c357tllrl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tllrl.values = true := by
  decide +kernel
theorem c357tllrr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tllrr.values = true := by
  decide +kernel
theorem c357tllr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560564021688) c357tllrl c357tllrr (by decide +kernel) c357tllrl_closed c357tllrr_closed
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3209832098232) c357tlll c357tllr (by decide +kernel) c357tlll_closed c357tllr_closed
theorem c357tlrll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlrll.values = true := by
  decide +kernel
theorem c357tlrlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlrlr.values = true := by
  decide +kernel
theorem c357tlrl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986479117772) c357tlrll c357tlrlr (by decide +kernel) c357tlrll_closed c357tlrlr_closed
theorem c357tlrrl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlrrl.values = true := by
  decide +kernel
theorem c357tlrrr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlrrr.values = true := by
  decide +kernel
theorem c357tlrr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560564020684) c357tlrrl c357tlrrr (by decide +kernel) c357tlrrl_closed c357tlrrr_closed
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3209832097228) c357tlrl c357tlrr (by decide +kernel) c357tlrl_closed c357tlrr_closed
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292319730104) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trlll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trlll.values = true := by
  decide +kernel
theorem c357trllr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trllr.values = true := by
  decide +kernel
theorem c357trll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986478679853) c357trlll c357trllr (by decide +kernel) c357trlll_closed c357trllr_closed
theorem c357trlrl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trlrl.values = true := by
  decide +kernel
theorem c357trlrr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trlrr.values = true := by
  decide +kernel
theorem c357trlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1560549996333) c357trlrl c357trlrr (by decide +kernel) c357trlrl_closed c357trlrr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3209898551085) c357trll c357trlr (by decide +kernel) c357trll_closed c357trlr_closed
theorem c357trrll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trrll.values = true := by
  decide +kernel
theorem c357trrlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trrlr.values = true := by
  decide +kernel
theorem c357trrl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 603457432661) c357trrll c357trrlr (by decide +kernel) c357trrll_closed c357trrlr_closed
theorem c357trrrl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trrrl.values = true := by
  decide +kernel
theorem c357trrrr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trrrr.values = true := by
  decide +kernel
theorem c357trrr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720805506027) c357trrrl c357trrrr (by decide +kernel) c357trrrl_closed c357trrrr_closed
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720866127197) c357trrl c357trrr (by decide +kernel) c357trrl_closed c357trrr_closed
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292386182957) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292319729100) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 712697457
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30df0c34fc01ff00400c100007f001000c0f0303c0f00c01
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc3033cc0cc30f300ccbc332cc3340032f00c8000e
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 712697477
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x856e3d6173175bbb585cc856f3d626e215bbb589b85d6f3d626e175b8f585cc856e3d626e215b800058c5d6e3d626e167480001800000000060087480001805d6e000163175bbb589b8
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175bbb5872d856eed61cb575b8f5872d610e000f496eb38003d25856e3d61cb40460f58811230801eb07404600002015d6f3d6173215bcf585cc0000000c806b75807ac1d
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292366804428) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xadd60000e08002000060e642bac4f57590aeb0ed5dbaebac4f5748c20000382232189eb1548c861dac55add789eb1540464f58841856f3d61cb40463b58841add7876b156ebaeb0ed5d
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ebaeb13beb642bac4efaeebaeb0ebebbaea000efad90a8003beb642bac3afac8c8627aae2610e000120c8c861daae2232001eab8ab75e1daae2add789eab8aeb38000483
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986479168226) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1605193008941) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x313d61da00f53d61dac0f58d627ac380018000), (unpackWindows 12 3 5 0x856ebadd90add7523200232b75dd67610e46100020000), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292366804428) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986479168226) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1605193008941) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 712697497
noncomputable def c360tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbaefa9ea6e215b807a9b8baefa76a6e215be9da9b8baee000163215b800058c000000006008748000180bad20000602ebb807a9b8
noncomputable def c360tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x460f58811856fa9e973004600002010000000c80615be9da5ccbaee01e973215b807a5ccbaefa769732ebbea7a5cc
noncomputable def c360tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292416227768) c360tlll c360tllr
noncomputable def c360tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x215bea7a72dbaefa769cb615be9da72dbaefa9e9cb6ebb807a72d610e000f4957758003d25add6000f49615b807a72d
noncomputable def c360tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x190abb4ed5d642a3d3b575775bb4ed5dadd6ed3b5757758f4ed5d01193d621048c869dac552321a9eb156b758f4ed5d
noncomputable def c360tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18852710465) c360tlrl c360tlrr
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 601832795165) c360tll c360tlr
noncomputable def c360trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadd73d4f576b75bb53d5d642aed4f575775cf53d5dadd63d4f57590a8f53d5dadd73d3b57590acf4ed5d5dd63d4f575775bb53d5d
noncomputable def c360trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17758003beb610e000120d7758000483add6000120c8c869daae223080000e08002000060e232001eab888c86a7aae2
noncomputable def c360trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720888671581) c360trll c360trlr
noncomputable def c360trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b75cf4ebebadd6ed3afad90abb4ebeb5dd73d3afad90a8f4ebeb642a000efad7758f4ebebadd63d3afad775bb4ebeb
noncomputable def c360trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x190acf53beb642aed4efad775cf53bebadd73d4efad775bb53beb5dd63d4efaeb758f53beb642a3d4efaeb75bb53beb
noncomputable def c360trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1720888650731) c360trrl c360trrr
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2986478681067) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1612172291421) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1a9eb4ed007a9ea6ed4c7a9cf4e769c3d380018000), (unpackWindows 11 3 5 0x10adeebbb21523200232b75aeeb610e46100020000), c360t⟩
theorem c360tlll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlll.values = true := by
  decide +kernel
theorem c360tllr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tllr.values = true := by
  decide +kernel
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292416227768) c360tlll c360tllr (by decide +kernel) c360tlll_closed c360tllr_closed
theorem c360tlrl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlrl.values = true := by
  decide +kernel
theorem c360tlrr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlrr.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18852710465) c360tlrl c360tlrr (by decide +kernel) c360tlrl_closed c360tlrr_closed
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 601832795165) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trll.values = true := by
  decide +kernel
theorem c360trlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trlr.values = true := by
  decide +kernel
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720888671581) c360trll c360trlr (by decide +kernel) c360trll_closed c360trlr_closed
theorem c360trrl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trrl.values = true := by
  decide +kernel
theorem c360trrr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trrr.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1720888650731) c360trrl c360trrr (by decide +kernel) c360trrl_closed c360trrr_closed
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2986478681067) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1612172291421) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 712697557
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30330c3cc03320c3340032000380c0100304f03c000c0f03000004030d
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 712697577
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30d30c3400c10f0073c01300343001cc004f03c000c0f030000040c01
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3cf30f3cc3383033cc0ccc33200038c032cc334003200cc830ce
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 2) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 712705217
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300c800e0c380c100c3c300004ccd
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 1992713217
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c10034ff000040c103c0cf000c0c30f0c03f0
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c03330cc33300380ce33343cd00c83ce
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 3272713217
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f00c800e30cc0c100c3c300004ccd
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 4552713217
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30f30cc0f20038c0f00cb0c1333400100c3c300307032
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 10952713217
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cd0000400c10c334f3f0000c0f0303c3c0fff0
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c3f3300c3c3033000c80c32000383333
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 16072713217
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccff00e00c800e30cf0c1330400100c3c300304ccd
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 17352713217
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd00c80c100c3c300004ccd
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffc33f3c800e30cfc3f
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 21192713217
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x34030d003043ff00000403c10f3c030f0033c0f030000c030300ccc033f0
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccc033f030cc00330c0cc03330033800320003803cd0c3340ccd03f340cce
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 2) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 2) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 22472713217
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303300cfc003200038030e003040cc1000c0f0300000430cd
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 712729537
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc00040fc33f03fc0fc0c3c00c0c30f0c3c3c
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc00e03383ce33f43fd0f0403d03f4032
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 712769237
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe30cc0c133f403203303cc00c3c300030001
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 712769257
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0400103043f000c3c3003c03cc
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803203f4cfd0ff400e
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 712769277
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cc03200f4cfd003800103040f000c3c300f303c1
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 712769337
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cc0f0e003380032000f430fd000380cc10000400c1003c000303c0c00f3000f3003c1
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 712769377
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cc3f33c0cf3303ccc3c03f000c3c3003c33f0
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f4fc1ff0403dc3043c1000700103073c1
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ecc3800e303bc0eccc8f320ff40320ccbf32
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcccf3f3ccff30f3b3cefc380cec338c33
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 712769397
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf043cc00040c133c03f000c3c3003c0ff0
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33303383ce30cc03203f4cfd0ff400e
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 712769437
noncomputable def c379t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3300c800e33f40010307cfd3ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c379t⟩
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  decide +kernel
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 712769457
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3333f4032003800100c3c300ff00c1
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 712769477
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703d00040c10f043f03fc00f000c3c3033c03fc
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce30cc0ce33383cecff4032c3f4cfd0ff400e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 712769537
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0400103043f000c3c3003c03fc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803203f4cfd0ff400e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 712769557
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0400103043f000c3c3003c03fc
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0ce0f3803203f4cfd0ff400e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 712777217
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf38c3300383fd00c80ce03f43c100f400100c3c300304cfd
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 3272785217
noncomputable def c385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3233c8cfd03f70fdf3f40c1c30400100c3c30c00703d
noncomputable def c385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc333f3bfcef03c00e0f38ff20fcb3f2ffcb3ce
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c385t⟩
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tl.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 1) c385tr.values = true := by
  decide +kernel
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 4552785217
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f3ce30cf00ecfc800e0f3803203f4cfd0304030f0c0001c3043f2
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 5832785217
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2c3f4cfdf3f40c1c307c3000c0c3000040fd
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf00ccc33c03f3ce3f3800e3fcbff20f3bfce
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 10952785217
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33333c30e0fc800e0f380fd33f400100c3c300304032
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 16072785217
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf200cb03233f40fdc3f7cfdc0f40c1c30400100c3c30f007c3d
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccffff3b3ce3f38c33f33800e3338ff20fcb3f2ffc83ce
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 17352785217
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2c3f4cfdf3f40c1c30400100c3c30c0040fd
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcfceff38c33f0383ce3fcbff2003b3ce
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 18632785217
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfdf3f403203040fd00c3c3000070fd
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff3f3bfceffc800e0f38c33
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 16072793217
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00c800e30cc0c100c3c300004cfd
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 18632793217
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0cfc3ff3fc00ef3f40320304030f0c000133f4c33
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 1032673257
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3300c800e03380c10f040cc00c00f0000400d
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 1032713257
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc3300c800e03380c10f040cc00c00f0000400d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 1032769257
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce30cc03d00c800e00040c100c00f003303c1
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 1032793257
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3303cc0ce00c800e0f380fd0f0403d00040300fc00cc03043fd
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 1032641337
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cc003200038030e0000400c1000c00330003300cc1
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 2312641357
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10c073013c070cc00c30300330001
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303f00e30cf0f2330403203c800e
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 3592641357
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00e30cc0f2c304032c3c8f010c07301000403003330ccc0040c1
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 4872641357
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c00e30cc0f200cb032c3c80c1cc04f01000403003330cc0c070c1
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 11272641357
noncomputable def c402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f20038c330c040c100c00cc0004032
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c402t⟩
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  decide +kernel
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 16392641357
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f010c073013c0400100c00ccc333c01
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc00e30cc0f2c304032c0cb0f2
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 1032649397
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33303338303300038030d000c800ce00f040001003040cf0000c000f000330000d
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 1032657397
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc0cce0c0cc030e000c8000e00338000d0330403c1000040030033c000cc00304030d
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 1032697397
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc340f0d0030403c1000340fcc0000400cc000c00cf000f300c01
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcc3ff303ccc30f30f3cc0cce0c0cc000e00cc80f32003380333
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1032705397
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3400c100f040ccc000c00cf0003300001
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcccc303300ccc00ce000c80c32000380cce
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1032713397
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe50132c4501149963174000000320100018bb48040004a3571100089946aa00004b176b8000000006000006317690228800264700450000201
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24b18bab00098c62ead4438000483011404ca24c0072658bab00092c5d4d8002631753601158c631748a20000382000800014380072651556
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18600791133) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x63189630996318bcb17026499440048000), (unpackWindows 5 3 5 0xe011445100020000), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18600791133) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 1032737397
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1cabca35731039404caf16ecc00002010000000c8040004a3571100089946aa15762651ae0000000006008a2000991c660800264700450000201
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x450132893bb3004ca24d5772651556510e000120f0438000483000800014395760000c2672ae00259248a2000038266080000e080072651556
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3222568905669) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26499440048000), (unpackWindows 12 3 5 0xbb30e55d577000e55d977280e5008a660845100020000), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3222568905669) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 1032753397
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33d03cf400c100f04003d00f300fcc000c00cf0003300001
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc30f30f3cc33f30c0cc03330003800ce033380f33
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 2) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 1032769397
noncomputable def c411t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33303338303300038033d000c800ce00f040001003040cf0000c000f000330003d
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c411t⟩
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  decide +kernel
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 1032777397
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc0cce0c0cc030e000c8000e00338003d0330403c1000040030033c000cc00304033d
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 1 3 2 0x0), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1032793397
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfd033f4003d00f040fc100cf400cc0000403f0000c00cf003fc000c1
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc00f30c0cc0333033cc0cce00f38000e03ff40032003380fce
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 1 3 2 0x0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1032689437
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc100cf000fc0000430f0000c0f03003cc0303c
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3033000380f0e0033803cd00f04000d0c3340032
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part110
