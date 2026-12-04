import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c720M : Machine 4 := unpackMachine4 2177495437
noncomputable def c720tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f0cc3c00f303fcc3ff30fc0c0f330000c330303c0c3f330
noncomputable def c720tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc333f03cfc3f3f03f3c3fcf0fc3c03cf0cf3c033f0
noncomputable def c720tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c720tlll c720tllr
noncomputable def c720tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcccf0033cf0cf0333ccc0f0f03c3ffc3fff0f00f3f03c
noncomputable def c720tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f3ff3cf03f330fc0fcf33f3cfccf00f3cf3cf0ff3c
noncomputable def c720tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c720tlrl c720tlrr
noncomputable def c720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c720tll c720tlr
noncomputable def c720trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfff0f3fcfcff3cffcff3f3c3fcf33f33cfc3f3f333fc
noncomputable def c720trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf334f0cdfc3343ccdf033430cdffff000f1033c730cd
noncomputable def c720trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c720trll c720trlr
noncomputable def c720trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff37f3cd03f37cfcd0cf3733cdff33403cdf0f34f3cd
noncomputable def c720trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf03ccc33f33ff37ffcd00f083ff3
noncomputable def c720trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c720trrl c720trrr
noncomputable def c720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c720trl c720trr
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcfcc3f00), c720t⟩
theorem c720tlll_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlll.values = true := by
  decide +kernel
theorem c720tllr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tllr.values = true := by
  decide +kernel
theorem c720tll_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c720tlll c720tllr (by decide +kernel) c720tlll_closed c720tllr_closed
theorem c720tlrl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlrl.values = true := by
  decide +kernel
theorem c720tlrr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlrr.values = true := by
  decide +kernel
theorem c720tlr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c720tlrl c720tlrr (by decide +kernel) c720tlrl_closed c720tlrr_closed
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c720tll c720tlr (by decide +kernel) c720tll_closed c720tlr_closed
theorem c720trll_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trll.values = true := by
  decide +kernel
theorem c720trlr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trlr.values = true := by
  decide +kernel
theorem c720trl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c720trll c720trlr (by decide +kernel) c720trll_closed c720trlr_closed
theorem c720trrl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trrl.values = true := by
  decide +kernel
theorem c720trrr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trrr.values = true := by
  decide +kernel
theorem c720trr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c720trrl c720trrr (by decide +kernel) c720trrl_closed c720trrr_closed
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c720trl c720trr (by decide +kernel) c720trl_closed c720trr_closed
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 2177535437
noncomputable def c721tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cc0f0f03cfc0f3f030000c330303c0c3c03c
noncomputable def c721tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c0f330cfcff0fd0c3f730fd3c3f403c2
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c721t⟩
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tl.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 2) c721tr.values = true := by
  decide +kernel
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 2) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 2177575437
noncomputable def c722tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03cf03f3c03ccc0f0f03cfc0c0f3f0000c330303c0c3f3f0
noncomputable def c722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff333fc3cff3f3fc00ff3c3fccc3f0f0fcfc3f033fc
noncomputable def c722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c722tll c722tlr
noncomputable def c722trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f430fdcc3f4f0fdffff000f10fff33ffc3fff3c0fd
noncomputable def c722trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c3ff33c33cf3cf00f080f33cfff4fffdffff433f3
noncomputable def c722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c722trl c722trr
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c722t⟩
theorem c722tll_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tll.values = true := by
  decide +kernel
theorem c722tlr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tlr.values = true := by
  decide +kernel
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c722tll c722tlr (by decide +kernel) c722tll_closed c722tlr_closed
theorem c722trl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trl.values = true := by
  decide +kernel
theorem c722trr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trr.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c722trl c722trr (by decide +kernel) c722trl_closed c722trr_closed
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 2177599437
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0cfccf3f3fcfcfc0fd00f0bc03c000c33030003c40f33
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 2180647457
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f0800cec03c403c2c0f083031cc0c7003c000c0003cf00f000f1
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c33f3ccfcff3f3f3cccff33f03380f33c3ccfff33
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 2187047457
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c00cf000ec0f0bc3c2f033b00f10000b3031000c3c03c003c403c2
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0cfcf33f3fcfcfcf333fccc0f333c0cff033c3ccfff33
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 2) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 2) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 2190247457
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf03c2f0f0bc0ce003c700f1000c3c03ccc0c403c2
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cffcfcf000f3c33c33f3f3cccff33ffccf33f3
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 2) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 2) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 2203047457
noncomputable def c727tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9df45ab23e2f7d16ac8f8bddd5ab171009d00ac8f84cf45ab23e277716ac5c4bddc5ab171277700ac5c400000000601337000058cbddc02b171277756ac5c4
noncomputable def c727tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cef5647ba677bd591ee9bb975ad6ac40049591ee902675647ba6ee58005ab1bb9602d6ac66e580002819df55ab23e2f7d56ac8f80000000ca06ee596b5ab1
noncomputable def c727tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1322135505144) c727tlll c727tllr
noncomputable def c727tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbddc02d58ba77716b562e0000c8f7099337000562e9ddc02d58b80006318c260001dc63098000771830200000194c08000631830200011ee0c0800047b8c26
noncomputable def c727tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13dc63138004c7b8c4e9def5ab3ceaf7bd6acf3a00138c6313a77b96acf3abdee5ab3ce809980acf3a9ddd5ad58baf7756b562e4cee5ab3ce933bd6acf3a
noncomputable def c727tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261783037486) c727tlrl c727tlrr
noncomputable def c727tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3263056912105) c727tll c727tlr
noncomputable def c727trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9def1ee317af7bc7b8c5ebdefdc63178099c7b8c5e4cef1ee3178099f718c5e4cefdc6317a77be318c5e02678c6317933be318c5ebdef8c6317a77bf718c5e
noncomputable def c727trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x131ee266c004959ed4f0012019666c004e31899b0013dc6266c00063064830001dc1920ef7bb23dc5e4ceec8f717a77bb23dc5e0000329920c0998003717
noncomputable def c727trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41257524318) c727trll c727trlr
noncomputable def c727trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbdefdc62f8c099c7b8be30267dc62f8d33bf718be39defdc62f8d33be318be39def8c62f8ef7bd59ed5f4cef567b57e77bd59ed5f02678c62f8ef7be318be3
noncomputable def c727trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9def5645ddef7bd5917779dee5645ddef7b95917774cef5645dde77bb23dbe3bdeec8f6f8c099b23dbe39def1ee2f8ef7bc7b8be34ceec8f6f8d33b9591777
noncomputable def c727trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321717173219) c727trrl c727trrr
noncomputable def c727tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41294622047) c727trl c727trr
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1260641358) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x647b1ee3b8c6318ad6a5ad405ad5912b235ab0b5600ac00ca00140018000), (unpackWindows 9 3 5 0x5ef79dee99dc099deee9ddc99b80048000), c727t⟩
theorem c727tlll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlll.values = true := by
  decide +kernel
theorem c727tllr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tllr.values = true := by
  decide +kernel
theorem c727tll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1322135505144) c727tlll c727tllr (by decide +kernel) c727tlll_closed c727tllr_closed
theorem c727tlrl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlrl.values = true := by
  decide +kernel
theorem c727tlrr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlrr.values = true := by
  decide +kernel
theorem c727tlr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261783037486) c727tlrl c727tlrr (by decide +kernel) c727tlrl_closed c727tlrr_closed
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3263056912105) c727tll c727tlr (by decide +kernel) c727tll_closed c727tlr_closed
theorem c727trll_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trll.values = true := by
  decide +kernel
theorem c727trlr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trlr.values = true := by
  decide +kernel
theorem c727trl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41257524318) c727trll c727trlr (by decide +kernel) c727trll_closed c727trlr_closed
theorem c727trrl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trrl.values = true := by
  decide +kernel
theorem c727trrr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trrr.values = true := by
  decide +kernel
theorem c727trr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321717173219) c727trrl c727trrr (by decide +kernel) c727trrl_closed c727trrr_closed
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41294622047) c727trl c727trr (by decide +kernel) c727trl_closed c727trr_closed
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1260641358) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 2212647457
noncomputable def c728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cc0c4f031fc0c4f03c000c3c03ccc0f3f03c
noncomputable def c728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c0f330cfccf0fef03f830fecc3fbf0fe
noncomputable def c728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c728tl c728tr
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c728t⟩
theorem c728tl_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tl.values = true := by
  decide +kernel
theorem c728tr_closed : every (GhostNGram.checkLocal c728M c728S 2) c728tr.values = true := by
  decide +kernel
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c728tl c728tr (by decide +kernel) c728tl_closed c728tr_closed
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 2219047457
noncomputable def c729tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3c400f10c3c7c03c000c0c030f00c33031
noncomputable def c729tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f8f03efc0f803c2fc3c4f002fc00b303e
noncomputable def c729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c729tll c729tlr
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33cf00ffc03c300f03ccc33f3cc03cf3fe0cffb33fe00ffb30fe3c3fbf0fef0ffbf3fe
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c729t⟩
theorem c729tll_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tll.values = true := by
  decide +kernel
theorem c729tlr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tlr.values = true := by
  decide +kernel
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c729tll c729tlr (by decide +kernel) c729tll_closed c729tlr_closed
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 2222247457
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f830f1cc3c403c2f00f33031000c0c030300f000f1
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cfcc03c30cfcc33c0f3300ff8c3fef0ff833f3
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 2) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 2) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 2238247457
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0cfccf3f3fcfcc03c2f03fb3031000c3c03c003c40f33
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 2) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 2196647477
noncomputable def c732tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc3cf0cf0cff030fc30ff0f00f300f0c33c00f30000c30030c3cc303f0
noncomputable def c732tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc73002f33c7c3f1f3fc400f1f03c7c3fcf03f3ccfcf3ff00cf1
noncomputable def c732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249660) c732tll c732tlr
noncomputable def c732trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333ce03f3b30cecc03b3f0ecf338f3c2cff0803c2cc30b3cc2ccf08ffc2
noncomputable def c732trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0fc3cf0cf3f33fcc0ff0c3c3ff303ccc33f3f003fcf0f
noncomputable def c732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c732trl c732trr
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3f00), c732t⟩
theorem c732tll_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tll.values = true := by
  decide +kernel
theorem c732tlr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tlr.values = true := by
  decide +kernel
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249660) c732tll c732tlr (by decide +kernel) c732tll_closed c732tlr_closed
theorem c732trl_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trl.values = true := by
  decide +kernel
theorem c732trr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732trr.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 2) c732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c732trl c732trr (by decide +kernel) c732trl_closed c732trr_closed
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 2) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 2228647477
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c20ffc73002f03c7cffc003c40ff1f03f0cff0f00f0c3f0000c3003003fc3c3fc
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf0fc3c3ff3f003cf0cf03ccc0ffecfffb30fe03f0b303eccff833f3
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62402) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62402) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 2177447497
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33ff03303ccc33f300f0b3033000c3c03c003c4f033
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 2177455537
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff00ffc00ff0c0fcf03f0c3fc3ffc00ff00ffc033f0000c0f0f03cfc3c03c
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf0ffcc0f330cfccf0cf00f080fcd0ff340ff1f3ff000f10cf340fc2
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 2177495537
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fcf3ff3c0fc03cf3cf3cf33f0f3f03ffc00cf0000c0f0f03f3c3c03c
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0ffccf0cf3f33c0fc203ccc3fcd00fc433cd00f0833f3
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 2177519537
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffc003c7c03cf03f3c3fc3cfc00ff0000c0f0f000fc0fff0
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3ff303c3cf0cf03f080f330cf343fcd00f0833f3
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 2177535537
noncomputable def c738tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcf3ff033fc3c3f3c3fc3cff0fff0f00f0f3f0000c0f0f003fc3c0fc
noncomputable def c738tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3c3ff303ccc33f33c33c3ffd00f080ff13fff000f10cff40fc2
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c738t⟩
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tl.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 2) c738tr.values = true := by
  decide +kernel
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 2) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 2177559537
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cf00f080f330cfcc00f1000c0f0f0f00f033fd
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 2) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 2177575537
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffc003c7c0fcf0ff00ffc03fc0fff0000c0f0f03cfc3c03c
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c3ff33c33cf3cf03f080f330cff43ffd00f0833f3
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 2177583537
noncomputable def c741tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc7c3fcf3ff000f13ffc3c03c000c0f0f03cfc3c0fc
noncomputable def c741tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c3ff33c33cf3cf03f080f3303ff43ffd00f0833f3
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c741t⟩
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tl.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 2) c741tr.values = true := by
  decide +kernel
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 2) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 2177599537
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3ff000f100ff3c3fc03ff0fff0f00f0f3f0000c0f0f003fc3c0fc
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcf3ff3c3ff33c33cf3cf03f080f330cff43ffd00f0833f3
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 2196647557
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33cfccf03ccc03c20cf3833f3033c400f13c3c40f3c000c3c03cf3cf0fcf1
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 2228647557
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc400f13c3c4f3f1f0ff00ffc000c3c03cf03f3cffc
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c3ff33c33cf3cf0fff80f3300f080fc20cff833f3
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 2) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 2) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 2196647577
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf03f0cfc303cccc00f000c30300cc30f0
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7cf10fc4ff1cff00f13cf3f3cc3f0cf1
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f38ccef3383ce3f0bfc2330bcc20f080ce
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 2228647577
noncomputable def c746tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f33f0c0f30f000c303003c03f0
noncomputable def c746tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc7cf10fc40f1cff0ffcfff0cf1
noncomputable def c746tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c746tll c746tlr
noncomputable def c746trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff83fe3ff8fc2330bcc20f0bfc2
noncomputable def c746trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c746tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c746trl c746trr
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746tll_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tll.values = true := by
  decide +kernel
theorem c746tlr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tlr.values = true := by
  decide +kernel
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c746tll c746tlr (by decide +kernel) c746tll_closed c746tlr_closed
theorem c746trl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trl.values = true := by
  decide +kernel
theorem c746trr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746trr.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c746trl c746trr (by decide +kernel) c746trl_closed c746trr_closed
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 2231847577
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff13c30833f1f3ff000f103fc7c03cf03f0c3f0000c0c0f033fc3c3fc
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0cc3c3f0f3c33c0f330cfccffc23cf080fc203ff83ff3
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 2196647597
noncomputable def c748tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ccfc003cc0f333000c30300cc30f0
noncomputable def c748tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc4cf1f3c73fc3cf3f3cc3f00f1
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c748tll c748tlr
noncomputable def c748trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf3f3cffce0f083ce3f38333
noncomputable def c748trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3cccff33ff0f303fc0f3c3c0cf
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c748t⟩
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tll.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tlr.values = true := by
  decide +kernel
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trl.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748trr.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 2228647597
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c2f3c43f103c4ffcfff0cf10ff00fcc3f03f000c3030c0f33fc
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf3fcfcf30fcc3333ffbffe33cfff3
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 3457455237
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0bcc20f0b3cdc0370cd33083f103c70f10f3003000300ccc0c73f1
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33f30ff03c30f3c3cff333cfcf33ccffc20ccf333fccfff3
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 3457455257
noncomputable def c751tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c43cc00c000c0330031
noncomputable def c751tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2cf340c2c30b0cd003700d03343cd
noncomputable def c751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c751tll c751tlr
noncomputable def c751trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3ccccf33fccffc20f0b3c23f08333
noncomputable def c751trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33c30f3fcfff3f03f30f
noncomputable def c751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c751trl c751trr
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tll_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tll.values = true := by
  decide +kernel
theorem c751tlr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tlr.values = true := by
  decide +kernel
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c751tll c751tlr (by decide +kernel) c751tll_closed c751tlr_closed
theorem c751trl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trl.values = true := by
  decide +kernel
theorem c751trr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751trr.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c751trl c751trr (by decide +kernel) c751trl_closed c751trr_closed
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 3457455297
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f100340f1c3c43f10f3003100c000c0333031
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf08cc2f3083c2cf340c203370cd0f370c2
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c752tll c752tlr
noncomputable def c752trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf33fccf33fccccf3f0cc333ff0803330cf333
noncomputable def c752trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c0cff33c3cfcc3cf0f003fc0f0c3ff0f
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trl.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752trr.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 3457455357
noncomputable def c753tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c40cc0f300310fc000c00c033003c030c
noncomputable def c753tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b30dc3373cd0fc73f1ccc40f1c3c700d
noncomputable def c753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c753tll c753tlr
noncomputable def c753trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33cf08fc2330bcc20f0bfc2
noncomputable def c753trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccff03c30ff3ccff3ffcf30f
noncomputable def c753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c753trl c753trr
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tll_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tll.values = true := by
  decide +kernel
theorem c753tlr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tlr.values = true := by
  decide +kernel
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c753tll c753tlr (by decide +kernel) c753tll_closed c753tlr_closed
theorem c753trl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753trl.values = true := by
  decide +kernel
theorem c753trr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753trr.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c753trl c753trr (by decide +kernel) c753trl_closed c753trr_closed
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 3457455377
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333103c40cc0f330310fc000c00c033003c030c
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023308002c008302cc370cd0fc73f1c0373cd
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33333cccc33f0cc333ff080330f0b3c23f0b033
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3f30f3c3ff0fffcfc0f33cfcf33fcc30f
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 3457455397
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc43cc00c000c0333031
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0b3c23f0bcc2c3373cd33083c2
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333cc333c0ccc33f0cf333
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33f30fffcfc0f0c3cf0f
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 3457455437
noncomputable def c756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfc0ff3c3c03f0cfc00f303c00c0c30f0c0c3c
noncomputable def c756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333700d03370cdc3c43f1fff303103c73f1
noncomputable def c756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c756tll c756tlr
noncomputable def c756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fccffc20ccf3330f0b3c2cf34cc2f308fc2
noncomputable def c756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccff03c30ff3ccff3ffcf30f
noncomputable def c756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c756trl c756trr
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756tll_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tll.values = true := by
  decide +kernel
theorem c756tlr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tlr.values = true := by
  decide +kernel
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c756tll c756tlr (by decide +kernel) c756tll_closed c756tlr_closed
theorem c756trl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trl.values = true := by
  decide +kernel
theorem c756trr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756trr.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c756trl c756trr (by decide +kernel) c756trl_closed c756trr_closed
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 3457455497
noncomputable def c757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc43fc00c003c03f3031
noncomputable def c757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cf08fc2ff0bcc2c3373cd33083c2
noncomputable def c757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c757tll c757tlr
noncomputable def c757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ff3ccff3ffcff330ccf3333ccccf3
noncomputable def c757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f0c3f30f3c3cccf
noncomputable def c757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c757trl c757trr
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757tll_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tll.values = true := by
  decide +kernel
theorem c757tlr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tlr.values = true := by
  decide +kernel
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c757tll c757tlr (by decide +kernel) c757tll_closed c757tlr_closed
theorem c757trl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757trl.values = true := by
  decide +kernel
theorem c757trr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757trr.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c757trl c757trr (by decide +kernel) c757trl_closed c757trr_closed
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 3457455557
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0bcc20f0b3cdc0370cd33083f103c70f10ff003000f00fcc0c73f1
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33f30ff03c30f3c3cff333cfcf33ccffc20ccf333fccfff3
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 3457455577
noncomputable def c759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c43fc00c003c03f3031
noncomputable def c759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f3080c2c0370cdcf370c2
noncomputable def c759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c759tll c759tlr
noncomputable def c759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cff3333cf3333f0bfc20cccf33
noncomputable def c759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33f30fffcfc0f0c3cf0f
noncomputable def c759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c759trl c759trr
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759tll_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tll.values = true := by
  decide +kernel
theorem c759tlr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tlr.values = true := by
  decide +kernel
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c759tll c759tlr (by decide +kernel) c759tll_closed c759tlr_closed
theorem c759trl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759trl.values = true := by
  decide +kernel
theorem c759trr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759trr.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c759trl c759trr (by decide +kernel) c759trl_closed c759trr_closed
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 3457455597
noncomputable def c760tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0370f10fc73f10ff303100c003c03f00f1
noncomputable def c760tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333f0bfc20ccc3c2cf34cc2f30b3c2
noncomputable def c760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c760tll c760tlr
noncomputable def c760trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf3fccc0f3c3cfcf3
noncomputable def c760trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0ff03c30fcc3ff0f
noncomputable def c760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c760trl c760trr
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760tll_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tll.values = true := by
  decide +kernel
theorem c760tlr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tlr.values = true := by
  decide +kernel
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c760tll c760tlr (by decide +kernel) c760tll_closed c760tlr_closed
theorem c760trl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760trl.values = true := by
  decide +kernel
theorem c760trr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760trr.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c760trl c760trr (by decide +kernel) c760trl_closed c760trr_closed
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 3457471217
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfccf0cf3c0cff03303ccc03c2f00cfc00d000c000f1c000b3033
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 2) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 3457495237
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0c37cf0df003400f100fc7cc0d033c0ff30003c0fc30000c0f0303ccc0030c
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33c33f30ffccfccf03f0bcfcd00f083ccd0c337cccdf0f340f33
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 3457495257
noncomputable def c763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cfcc030c3c3033000c0c30f0c0f30
noncomputable def c763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc343f1ccc40f1c3c73f1
noncomputable def c763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c763tll c763tlr
noncomputable def c763trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff083c23f08cc23337ccdcf37cc2
noncomputable def c763trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c763trl c763trr
noncomputable def c763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c763tl c763tr
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763tll_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tll.values = true := by
  decide +kernel
theorem c763tlr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tlr.values = true := by
  decide +kernel
theorem c763tl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c763tll c763tlr (by decide +kernel) c763tll_closed c763tlr_closed
theorem c763trl_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trl.values = true := by
  decide +kernel
theorem c763trr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763trr.values = true := by
  decide +kernel
theorem c763tr_closed : every (GhostNGram.checkLocal c763M c763S 1) c763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c763trl c763trr (by decide +kernel) c763trl_closed c763trr_closed
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c763tl c763tr (by decide +kernel) c763tl_closed c763tr_closed
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 3457495277
noncomputable def c764tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c430c3c33f0c0cc0f3000c0c30f0c3f30
noncomputable def c764tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccdcfc700d03c70f10fc730d
noncomputable def c764tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c764tll c764tlr
noncomputable def c764trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccfc2ff08333f3083c2030b0c2330b3c2
noncomputable def c764trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccfffcfc0f33cfcf33fcc30f
noncomputable def c764tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c764trl c764trr
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c764t⟩
theorem c764tll_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tll.values = true := by
  decide +kernel
theorem c764tlr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tlr.values = true := by
  decide +kernel
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c764tll c764tlr (by decide +kernel) c764tll_closed c764tlr_closed
theorem c764trl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trl.values = true := by
  decide +kernel
theorem c764trr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764trr.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c764trl c764trr (by decide +kernel) c764trl_closed c764trr_closed
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 3457495297
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cf0c03c030f003cc03c203ccc33f30c33400f1f0034030c000c0f030300c430c2
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 2) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 3457495337
noncomputable def c766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0cfcc000c303033000c0c30f0c0f30
noncomputable def c766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dc3c43f1cfc73313c33f0cc0c40f1
noncomputable def c766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c766tll c766tlr
noncomputable def c766trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc2330bcc20f0bccd03370cd33373cd
noncomputable def c766trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0f0ccccf33fcc30f
noncomputable def c766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c766trl c766trr
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766tll_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tll.values = true := by
  decide +kernel
theorem c766tlr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tlr.values = true := by
  decide +kernel
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c766tll c766tlr (by decide +kernel) c766tll_closed c766tlr_closed
theorem c766trl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trl.values = true := by
  decide +kernel
theorem c766trr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766trr.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c766trl c766trr (by decide +kernel) c766trl_closed c766trr_closed
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 3457495357
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3c3000c3033c0c0cc0f3000c0c30f0c3f30
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30373f1003700d03c70f100c7031ccc43f1
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080c2330bcc23337ccdcc340cdc3373cd
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3fcfc0fff0833333cc30f
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 3457495377
noncomputable def c768tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc50125b4800002834025b655423480096d56508d20025b659423480096c000a8d20025b015423480000000000c0000002a379c240000108de7090025b55542348
noncomputable def c768tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xf5cc559655413d73196595504f5cc015655413d73155595504f5cc655655413d73195555504f5cc559555413d73000155504f5cc015555413d73155555504f5cc65955541
noncomputable def c768tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 270256522138921) c768tlll c768tllr
noncomputable def c768tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x96d2659650650002402a379b496d25556506525b499559419496d25596506525b495655419496d26595506525b480555419496d25555506525b499555419496d201565065
noncomputable def c768tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x96e0655659910008156596645b3e06595599125b800559664496e0555659916cf8155556645b3e06555599100025942379b5b3e0000559916cf8005556645b3e055955991
noncomputable def c768tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40081350253) c768tlrl c768tlrr
noncomputable def c768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165828687646821) c768tll c768tlr
noncomputable def c768trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1b3d76595643225b3c05599209b3d7555564326cf5d955590c9b3d75595643200002379c1809b3d70005643200081965966440260659659910000000c51809b3d701556432
noncomputable def c768trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x98de71b1b000019664809c0000659909030096c0003485c000900315b1b000259659920800000c51890325b3d95599208025b559664820000196599208000079c18903
noncomputable def c768trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165817234121858) c768trll c768trlr
noncomputable def c768trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x25b2a378f730096d08de3dcc025b559652670096d9659499c00096599206f0096c0559499c025b5556526725b3c0564817c96cf5559205f25b3d9564817c025b65565267
noncomputable def c768trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2596596e4db3d755940c8f6cf5d9650323c000955965b936cf5c0550323db3d755540c8f25b3d54235dec96cf6508d77b6cf5c000a323db3d765540c8f
noncomputable def c768trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165815813461883) c768trrl c768trrr
noncomputable def c768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2591301378111) c768trl c768trr
noncomputable def c768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2612776032657) c768tl c768tr
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 26 3 6 0x6508d542300a8d08de2a37a379c6596556596556555590156596555595595555555405550005596505594195505554005500002800c50000c0000), (unpackWindows 5 3 6 0x25b6cf5c96cf000240000), c768t⟩
theorem c768tlll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlll.values = true := by
  decide +kernel
theorem c768tllr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tllr.values = true := by
  decide +kernel
theorem c768tll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 270256522138921) c768tlll c768tllr (by decide +kernel) c768tlll_closed c768tllr_closed
theorem c768tlrl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlrl.values = true := by
  decide +kernel
theorem c768tlrr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlrr.values = true := by
  decide +kernel
theorem c768tlr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40081350253) c768tlrl c768tlrr (by decide +kernel) c768tlrl_closed c768tlrr_closed
theorem c768tl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165828687646821) c768tll c768tlr (by decide +kernel) c768tll_closed c768tlr_closed
theorem c768trll_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trll.values = true := by
  decide +kernel
theorem c768trlr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trlr.values = true := by
  decide +kernel
theorem c768trl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165817234121858) c768trll c768trlr (by decide +kernel) c768trll_closed c768trlr_closed
theorem c768trrl_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trrl.values = true := by
  decide +kernel
theorem c768trrr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trrr.values = true := by
  decide +kernel
theorem c768trr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165815813461883) c768trrl c768trrr (by decide +kernel) c768trrl_closed c768trrr_closed
theorem c768tr_closed : every (GhostNGram.checkLocal c768M c768S 2) c768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2591301378111) c768trl c768trr (by decide +kernel) c768trl_closed c768trr_closed
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 2) c768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2612776032657) c768tl c768tr (by decide +kernel) c768tl_closed c768tr_closed
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 3457495397
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c43313c33f0c00c4f30fcc3c3000c0c300cc030c
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccdcf340cdc334ccdcfc700d03c70f10fc730d
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf33fcccc33f0cc3333f0bfc2330bcc20f08033
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c30f3c3ff0f003cc0ff3ccff3ffcfc0f
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 3457495437
noncomputable def c770tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c770tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc343f1cfc700dccc40f13cf3f3cc0c70f1
noncomputable def c770tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c770tll c770tlr
noncomputable def c770trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bfcd330bcc20f373cdc334ccdf334fcd
noncomputable def c770trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3fcfc0fff0833333cc30f
noncomputable def c770tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c770trl c770trr
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770tll_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tll.values = true := by
  decide +kernel
theorem c770tlr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tlr.values = true := by
  decide +kernel
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c770tll c770tlr (by decide +kernel) c770tll_closed c770tlr_closed
theorem c770trl_closed : every (GhostNGram.checkLocal c770M c770S 1) c770trl.values = true := by
  decide +kernel
theorem c770trr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770trr.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 1) c770tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c770trl c770trr (by decide +kernel) c770trl_closed c770trr_closed
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 3457495477
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cfcc033c3cf033000c0c30f0c0f30
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc343f1ccc40f1c3c73f1
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff083c23f08cc23337ccdcf37cc2
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 3457495497
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cfcc033c3cf033000c0c30f0c0f30
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc03730d03343f1ccc40f1c3c73f1
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33f0bfc20ccfcc2f3373cd33083c2
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f3fcfff3f03cf0f
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 3457495537
noncomputable def c773tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3cfcf00f00fc033c0cc0f3000c0c30f0c3f30
noncomputable def c773tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc733103c70f13ff3ffc33f3cfc0ff3031
noncomputable def c773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c773tll c773tlr
noncomputable def c773trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b3cd330bcc2c334ccdc03730d0337ccd
noncomputable def c773trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf3fcfc0fff0833333cc30f
noncomputable def c773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c773trl c773trr
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773tll_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tll.values = true := by
  decide +kernel
theorem c773tlr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tlr.values = true := by
  decide +kernel
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c773tll c773tlr (by decide +kernel) c773tll_closed c773tlr_closed
theorem c773trl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773trl.values = true := by
  decide +kernel
theorem c773trr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773trr.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c773trl c773trr (by decide +kernel) c773trl_closed c773trr_closed
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 3457495557
noncomputable def c774tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cfcc033c3cf033000c0c30f0c0f30
noncomputable def c774tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33700dcc343f1ccc40f1c3c73f1
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c774tll c774tlr
noncomputable def c774trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff083c23f08cc23337ccdcf37cc2
noncomputable def c774trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33c30f33ccff3f03cf0f
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tll.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tlr.values = true := by
  decide +kernel
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trl.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774trr.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
