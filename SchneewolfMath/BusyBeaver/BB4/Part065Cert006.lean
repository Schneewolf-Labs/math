import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c623M : Machine 4 := unpackMachine4 17676645367
noncomputable def c623tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc3e176de58218800f796003e176de581ef85db796003e003de581ef800f79600000000040000068e9100000003df4f30f800f7960
noncomputable def c623tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x310c1ef2ac1c3de7bcab061879ef2ac17c307bcab040f79ef2ac100000008a040001d22281001e7bcab05ef79ef2ac1
noncomputable def c623tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2304348223840) c623tlll c623tllr
noncomputable def c623tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa00016280f8000038286200000e080001efa382861edbcab05f0c36f2ac103dedbcab05ef7b6f2ac1c3dedbcab0710c36f2ac1
noncomputable def c623tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30f780f782e001fa3a60b80f780f782e7bde03de0b80f85f47c267c30000207b10c000081e7c307bea078007800082e
noncomputable def c623tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781096330) c623tlrl c623tlrr
noncomputable def c623tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2070883009) c623tll c623tlr
noncomputable def c623trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3eb76dd729efa80f75cac3ea03dd72a18a80f75ca861f76de0b9f0c00f783603df76de0b9ef7ddb782ec3df76de0b80fa80f75ca
noncomputable def c623trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5f474837be07bb717b0f81eedc5e862003ddbab0f80007c5ec3eb76dd72a18addb75ca7be0001f17a1880007c5e
noncomputable def c623trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128925652426) c623trll c623trlr
noncomputable def c623trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc3de7badf5c0079eeb7d703de7badf5def79eeb7d7c430001ef0df0c1eedbc3000074ade5c0078007bc37c30001ef0f10c1eedbc3
noncomputable def c623trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x310c36eb7d7c3dedbadf5e187b6eb7d77c30dbadf5c0f7b6eb7d77c307badf5f10c1eeb7d7001edbadf5def7b6eb7d7
noncomputable def c623trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2304148158423) c623trrl c623trrr
noncomputable def c623tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46999) c623trl c623trr
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2304116750382) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3df576dc07b9eedd1d37d1c0038000), (unpackWindows 12 3 5 0xc430f86218861f07be007c2187e1ef7bde07bc0078000), c623t⟩
theorem c623tlll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlll.values = true := by
  decide +kernel
theorem c623tllr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tllr.values = true := by
  decide +kernel
theorem c623tll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2304348223840) c623tlll c623tllr (by decide +kernel) c623tlll_closed c623tllr_closed
theorem c623tlrl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlrl.values = true := by
  decide +kernel
theorem c623tlrr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlrr.values = true := by
  decide +kernel
theorem c623tlr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781096330) c623tlrl c623tlrr (by decide +kernel) c623tlrl_closed c623tlrr_closed
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2070883009) c623tll c623tlr (by decide +kernel) c623tll_closed c623tlr_closed
theorem c623trll_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trll.values = true := by
  decide +kernel
theorem c623trlr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trlr.values = true := by
  decide +kernel
theorem c623trl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128925652426) c623trll c623trlr (by decide +kernel) c623trll_closed c623trlr_closed
theorem c623trrl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trrl.values = true := by
  decide +kernel
theorem c623trrr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trrr.values = true := by
  decide +kernel
theorem c623trr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2304148158423) c623trrl c623trrr (by decide +kernel) c623trrl_closed c623trrr_closed
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46999) c623trl c623trr (by decide +kernel) c623trl_closed c623trr_closed
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2304116750382) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 17676645487
noncomputable def c624t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3cfc0e33cc0ff30c8031c0c8ffc00003fcfff0c0e
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c624t⟩
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  decide +kernel
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 17676645527
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b5c7ac26a5cd71eb09a900000008a040005722281035c7ac26a40d700f58586b5c03d616000000f5cb4000000004000001eb91006b9403d6161cd700f5858
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6bac0001c780068000726000a00012280029eb948a72ac0001c780d70000382559c0000e09cd69eb09b9035a7ac26e5ad69eb09b96b9a7ac26e5d670000382
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1777011129) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x735c001ed580d700f55666ba603d5309ae50007b566b5c001ed580d980f54c26b6603d5309ae680f57266b5a03d5c99cd680f5726001a7ae5c99cd980f54c2
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6b5c7aa5b3dcd71ea96cf735a7aa5b3dae69ea96cf035c7aa5b3c0069ea96cf035a7aa5b3dcab0007abb00015ca5a5c0068007abb6bac001eaedad69ea96cf
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38551) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57580410662) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3d7203d40038000), (unpackWindows 12 3 5 0x6bace559cd735ae035cd735cd6b5ad035a0035ae50000), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1777011129) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38551) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57580410662) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 17676645547
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cc4cf31c00c7c3fc000c40f31c0ff3c3c000ff303c00000003c030f00c3fc
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff1000cb3ff1f3fc43ff13ffc40ff1c3fc4ff310fcc73f31ffcc4cff1
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c626tll c626tlr
noncomputable def c626trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cefcf3833ce3033bc0ceccf3bf3f2c003b33f20c0c833f23cfc8300e
noncomputable def c626trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc3fff33fffcfffcffff00ff03fff30f3c03cc30f3003ff0fff
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trl.values = true := by
  decide +kernel
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trr.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 17676645567
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e7bcab040f79ef2ac100000008a040001d2228186207bcaac40f800f79607be003de58000000f7dbc000000004000006ce9100c41803de5820f800f7960
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7c307bee0780f85f67c26000bb3a562a0cc000081e7c30000207a188000038200007bece080f8000038283de7bcab071079ef2ac166200000e08002800058a
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128054528705) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7be0001f17a0f80007c5e83ea03dd72b10a80f75cac418001f17b10780f782e03ea03dd729ef780f782e001fb3a60b80f780f782e83de03de0b9efa80f75ca
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc41e7badf5e1881eeb7d703de7badf5def79eeb7d783de7badf5e0cc0007bc37c30001ef0c0001d2b79700017d9d20c000000b797001e001ef0c0079eeb7d7
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2304250967662) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2013268014) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf7d80f7d9d37d9c0038000), (unpackWindows 13 3 5 0x3e1883310c420f83df003e1883e0f7bdef03de003f1060000), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128054528705) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2304250967662) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2013268014) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 17676645587
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e7bcab040f79ef2ac100000008a040006d222817c307bcaac40f800f79607be003de58000000f7dbc000000004000005f69100861803de5830f800f7960
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf81efbc26001e00020b8002df6958ac3300002079f0c000081e66200000e0a1880000382c3de7bcab061879ef2ac103e00000e08002800058a
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128054528705) c628tll c628tlr
noncomputable def c628trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc3e0001f179f0c00f766e862a03dd72a1860007c5e7be0001f1780fa80f75ca7bea03dd72b0f780f782e03de03de0b9ef780f782e861e03de0bb0fa80f75ca
noncomputable def c628trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x21879eeb7d77c307badf5c0f79eeb7d77bde7badf5f0f79eeb7d7c330001ef0df0c0007bc30000002de5c0006d2b797001e001ef0c0079eeb7d7
noncomputable def c628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32486531) c628trl c628trr
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2113312814) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1efb01ef7da40038000), (unpackWindows 12 3 5 0x7c3186630f83df003e10c3f0f7bdef03de003e1860000), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128054528705) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628trl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628trl.values = true := by
  decide +kernel
theorem c628trr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628trr.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32486531) c628trl c628trr (by decide +kernel) c628trl_closed c628trr_closed
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2113312814) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 17740693207
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccff3303b0f2cfc8f0ecccb03230c803100003000f34f32
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 17740773207
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cca000071e000a00012280029e7748a651c0000e0a31880f38d102dc0000e0a3470000382732203ce34400000f3bad5b9803ce3440000002281000000004000001e7710000013b88a0591880f38d1
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6468001e6ee31a00079bb0016001e6ec000000959700013ba565dcca00079bb8c62001e939cc88007a4e6462001e9380059e777268c680001c7800580007265b98001e9380b700f365e
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1724966242078) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3cee03cc0038000), (unpackWindows 10 3 5 0x231a3234732918c5918b99102dcb7300058000), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1724966242078) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 17039869207
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c800d00c8f000000c000c00031
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0c3c30f0033cc8c0e3c3b303
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 17039893207
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0ec00c00d0000c0000c4c32
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 17039909207
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0c3c30f0033038f0ecc0cc3200340323c00000300030000c4f32
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 17039917207
noncomputable def c634t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3038003c00c00d0000c0000c4c32
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  decide +kernel
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 17039973207
noncomputable def c635tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf30330c00330000c0000003000cc00030c0
noncomputable def c635tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c8c33d0c0c8c03d000c40331000f4033d
noncomputable def c635tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c635tll c635tlr
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ffcc0ff00ffcc33f3000cc03f003fc3cce0c33b30ce0c03b30f20f3cb3cf2cc03b3cce
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c635t⟩
theorem c635tll_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tll.values = true := by
  decide +kernel
theorem c635tlr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tlr.values = true := by
  decide +kernel
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c635tll c635tlr (by decide +kernel) c635tll_closed c635tlr_closed
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 2) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 2) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 17039989207
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803d30c8f000000c000c00031
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c3cf0f3033038f0ec00f0c3
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 17039997207
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff030f0c3c00cc0e3c3b30330c803100f43000000c003c00f32
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 17359893207
noncomputable def c638t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc30320c038c033000c4000d000003000cc000c00d
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c638t⟩
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 2) c638t.values = true := by
  decide +kernel
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 17359909207
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc300e300ccc00d000033000000c43032
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 17359973207
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f20c0cb303200cf40331300f4c33dcf3000cc00f30030c0000033000cc3000031
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3ff303fc03ff30cfcc033300fc00ff0f33830cecc338300e0f3cb3cf2cc03b3cce
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 2) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 2) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 17359981207
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03303fcc0ec0f4c32f03bcf1c3c4cf1c0c4000300003103c403d
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 17359989207
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ecc0c830f2cc3c8c03d000033000000c43032
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ffcc0ff00ffcc03f0c33b30ce300cc00ff
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 2) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 2) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 17679869207
noncomputable def c643tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c34003103cc4030d03f003fc00000030c0cc3033fc0
noncomputable def c643tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff200fcb03f20cfc800f233c343032cc0cb00f2
noncomputable def c643tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c643tll c643tlr
noncomputable def c643trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033ccf383fcecff3b30ce0ffc8300ecc03833ce
noncomputable def c643trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcc3ff03ffcc03f30fcc0ff333fcc00ff
noncomputable def c643tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c643trl c643trr
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c643t⟩
theorem c643tll_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tll.values = true := by
  decide +kernel
theorem c643tlr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tlr.values = true := by
  decide +kernel
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c643tll c643tlr (by decide +kernel) c643tll_closed c643tlr_closed
theorem c643trl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trl.values = true := by
  decide +kernel
theorem c643trr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643trr.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c643trl c643trr (by decide +kernel) c643trl_closed c643trr_closed
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 17679893207
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcc0ffccccf0ec0cf0f33cc830d30c8fc00000cc000c4c0e
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 17679909207
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0d00c34c30d000c43fc0cff000f310cf033cc000f0330c00000030c00f30333c0
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc8300eccfcb3cf20cfc83ff2cfccb3c32cccc80c320c0cb30320f0cb30f2
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300cc3fcecff38cc330cf3b30cecf33b330e0f03b3c0ecfc3b33ce
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc00ff303fcc3ff30cfcc03f330fcc3f3303ccccf333fcccf3f
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 2) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 2) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 2) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 17679973207
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cb30f20c0c8033d30cf73032000c43cc0cf30330c00000030c0033000331
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcc3ff003fcc03f30cfcc0ffcf33b30ce0f33b300ecf3c8300e0c338c033
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 2) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 2) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 17679989207
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33d03cf40f31cff00003100cf733c003f0330c00000030c00cf003fc0
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03b300eccfc83ff2cffc83cf2cf3cb30f20c0cb3032033c833f2
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303ccccf30ff3b3fce300cf3cce0cf3b30cecfc3830ce0f33b33ce
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff333fc03ff30ffccf3f003fcc03f30fcccff330cfcc0ff
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 2) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 2) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 17558245367
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fccff03ccc0ef038c3ff0c803230c8c0c000000c00c400e
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 17558245567
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fc3f303fff0ef038f0e03380f230c8f3230f00000c0003c00c4c0e
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 17190269207
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c83323c34c0d0c37032ff03cc03f03f000003c003300031
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc303fccc33cf80c30f0f3f230fb0f23cc80f20fc833e
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 17190277207
noncomputable def c651t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ec00cc0d0003c0000c4c32
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  decide +kernel
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 17062309207
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xdfc03cc000c43000000c00f000f00
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f8f3e030cf323c3403230c803e
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 17190309207
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0df3000310034f000000c00f003f00
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f8f3e030cf3200c8c320cc803e
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 17254309207
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c340310034c0d3c03f000000c00f003cc0
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000c303030cc3e30c8f3200f8f3e
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 17830309207
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff30f83f200f80f300c800d3037c000000c0000c4c32
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 17894309207
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f303fcc3e30c803e03cc00d3037c000000c0000c4032
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 16678317207
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e00fcc0d0003c0000c4c32
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 16678373287
noncomputable def c658t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e00fc0310003c000330c3d
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c658t⟩
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  decide +kernel
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 16678373487
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403130f4cfc0003c0003f3cfc
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3ff0c8c3ef0fbc3f
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 16678389227
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c4c3d3033c0c0003000f000031
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff3f80ff33fc0fef0c8c3ef0f8cfe
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 16678389247
noncomputable def c661t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff30f80fec3fb03130f4c0c0003c0000c4c32
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c661t⟩
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  decide +kernel
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 16678389327
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3230f80fe30300310003c000030c3d
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 16678389387
noncomputable def c663t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3e03f803f00c4c3d0003c003030c32
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  decide +kernel
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 16678389427
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e03f80310003c0030f0c3d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 16678389447
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f0c4c3df0f7c3c0003c0030f0031
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfe30fbc3e03fbcfe
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 16678389467
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f7c3c0003c0030f0031
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfe30fbc3e03fbcfe
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 16678389527
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff0cfcf3f03fc30f3c3c0003c000f000fc
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0fe33f8ffe33c8ff20cc4c3d30c8c3e
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 16678389567
noncomputable def c668t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e03f80310003c0030f0c3d
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  decide +kernel
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 16678389587
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c3e03f80310003c0030f0c3d
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 16678397207
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c8c3e00c4000f000c3d
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 17071845267
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f230cb3323cc8f0c00c4c0c00003000c33032
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc303ffcc30f0cfc3f00ff03cfc8c3e3cf8cc3
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 17071845327
noncomputable def c672t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ef00c031000000c3030c32
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  decide +kernel
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 17071845367
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c403230c8c0c00003000030f0c
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffc0c0c3f30fc0330f8f3e300cf03
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 17071845387
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0300fcc320000c0c00c4c3e
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 17071845527
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3200c4ffcfff0331f3f00fc33f0c3c00003c0f0f03fc
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff33ffc3f03ffcfffffbcfe3ffbc3e3fc8c3e33fbc03
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 17071845567
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc3230f80310000c3cf0f0c32
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f33fbcfef00fc3f
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 17071845587
noncomputable def c677t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f0c32
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  decide +kernel
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 17391909207
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0ff30fbc3e30cfc0d30c80310003c00303403e
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 17391981207
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffd30c83fd33f7cfd3ff4c3df0f40310003c000fc40fd
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3ffffff0fc0ff33fcffefff8cfe30fbc3ef3fbc33
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 17391989207
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e30cbc3230f8c3d0003c0000c7c3d
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f33fbcfef0cfc3f
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 17391997207
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0fbc3303ffc3d30c80310003c0030f4c3e
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 17711845327
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc0fffcccf3ef0cfcf33cc803130c8ccc000030c3f30c3e
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 17711845367
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbfcc00c4331f3303cc00003c03330fcc
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfbff230fbc3e33cbcf20cc8f32fcc8ff2
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cff3303cccf33ffbffefcf8cfef3fbc33
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ffffcfc3ffcfccff
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 17711845387
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e33f8cf2f3c8c3e00c4c320000cccf333c32
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3ff0cfc3f0cfc0ff
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 17711845527
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf23fc8c3200c4331f0c83fc3ff0cfc00003c0f3f3ffc
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffffff03fccfff3ffffef0cfcfef0f8cfe3ffbc3f
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 17711845567
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0ccffefff80fff0f8c3230fbcfc0000cfc00c43fe
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 17711845587
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfef0c8c3ef0f80310000cfcf3f0c32
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cfc3f03ffcff
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 17590245367
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc8cf2f3c8f32f0c8332fcc83313f30031333000003000cc0f30c32
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffcf3f03ccc3f03fcffe33fbcfe3cf8c3ef0f833efcfbffe
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 16694309427
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4cfcf3f03fc30f3c3c0003c0003000fc
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3e33f80ff33c803e3037c0d30c8c3e
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 16694317427
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc3230f803f03f00310003c0030f0c0d
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 16694389427
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff0031f3f03fc3ff3c3c03f03c00003c0030f0cfc
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff33fbcfe3ff8ff230f8c3230f7c3d33c80fe
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 16694397427
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f4c3230f80fc0003c0030f0031
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 17590245567
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8ff20cc4c3233c83fc3ff00fc00003c033f0031
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f303fccff0ff8ffef0f8cfef3fbffe
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 17404645287
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f80fec3fbff2cfc8ff230f8c3200c70313f300003333cccff303f2
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcfffc3ff03f03fc3ff3fcc3f3cfccffe0ffb3fefffbff3
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 17404645487
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f83f230fbc3e00c4c320000cfc3ff3c32
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff33ffcfffff83f3f3f83fe3ffbc3f
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 18134309207
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc00fff0038f0033c30fc0320c0c8003100000f0000c034000e
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0xf0c0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 2) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 18134389207
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c8303df00c8003100000f00000c000c31
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc333f003fcf0c3f003800ce3c00c303f
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 18150389207
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00cf0f2fc3cbc03ef00f7c032000033000000c43032
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffff0ff0cffcf3fffc0fc00ff3c30ff0c30c0fcf0ff
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 18307045267
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f230cb3323cc8f0c00c4c0c00003000c33032
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fcfc3ff0cc3f330fcc3cfcbc03fc0c3c3
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 18307109287
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c803100340323c00c0c0000c000c00f0c
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffcc330fcf3ffc0c0c3c00fc03cc0f0c3
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 18307189287
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3203c803100f4c323c00c0c0000c000c00f0c
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03ff3c3ff0cc3fc30fcc3f00f303fc0c3c3
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 18307045327
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc031000000c3030c32
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 18307109347
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0c3f00ff03f30cc3200340323c300000c00c0c00c4f32
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 18307189347
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc803d30c8f0c00003003030031
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 18310245367
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000c0c00c400e
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 18313445367
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000c0c00c400e
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 18316645367
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc803230c8f0c00003003030031
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc0c3003bc03fc0fcc3
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 18319845367
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000fc0330fcc320000c0c00c400e
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 18326245367
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000c0c00c400e
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 18329445367
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000c0c00c400e
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 18332645367
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0c3f00ff03f30cf3200c8c323c300000c00c0c00c400e
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 18335845367
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000fc0330fcc320000c0c00c400e
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 18345445367
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbc3130c80310000c0cf030c31
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30fbc3ef00fc3f
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 18348645367
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000c0c00c403e
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 18351845367
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3200c403230c8c0c00003000030f0c
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30cc3f3cfff03300fc033c0c0c3
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 18358245367
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c83323cc8331f33003130c80cc3c33f0c30300000c000c0f030ccc
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc0ff33fcf3f30ffc3ffcfc0c3f00ff033cf8c3ef0f833efcfbcc3
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 18364645367
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8c323cc8f0c00003003030031
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 18367845367
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f030fc03fc0fcc33cc803130c8c0c00003003c3003e
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 18307045387
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3f03fcc03f00c03f00c4c32000000c3030003
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 18307045527
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43310ff0ffcfff00fc33f0c3c00003c0f0f3cfc
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f33c8ff2f00c0ff
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 18307061547
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30cbc0330fc00d0000c3c00c40cd
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 18307093547
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0fff30fc03fc0cc3f30c80310334c3c00003003cf0f32
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 18307101547
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340cd0c34c0df034f0d0cc7f3c00c7c3c0000c3c3cf000d
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fc3fffcffc3f3cfc0fff30fc03fc0cf32f334c3233c8c3f
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 1) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 18307109547
noncomputable def c724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0c3f00ff03f30c3320334c323cf00000c00c3c00c4f32
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  decide +kernel
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 18307117547
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0fff30c303fc0cc3f3cc80cd30c8f3c0000c3c00c7c03
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 18307133547
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0fd0000c3c00c4c32
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 18307141547
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40310000c3cf0f3c31
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30cbc32f00fc3f
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 18307157547
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc0fd0000c3c00c4c32
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 18307173547
noncomputable def c729tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8a0400056e2281001b2adeb11b17deb7aac001a001ab10006deb7ac46c5f2adeab1b178012aac7adf2adeab00005eb7100000000004000001ab71007ade004aab1eb7deb7aac
noncomputable def c729tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xd8800030300000025a5c002cab748a000a00012280029ab748a000b7add2296f5d6f5bbd8bd75bd6ef62f58255bbd00015bd6ed56f58255bbd03620956ef40d8d6f5bbd
noncomputable def c729tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 875445) c729tll c729tlr
noncomputable def c729trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1b1780125d77ade6add75db1780065d78bd6000252deb780065d77ade004975c006cab78a7001b7ade29c00680008a75bd6000246e2f5800091b001a6ade29d6f5800094b
noncomputable def c729trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22f5d6f57df03635bd5f7c0d882557df5bd60955f7e2f582557df5bd75bd5f7d6f580d57df8bd60355f7deb7deb75d77adf2add75db17cab75d76c5f7add75c0d880d57df
noncomputable def c729tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1861762119127) c729trl c729trr
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91133591) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5eb7956e6adeb7a825501aa00480030000), (unpackWindows 7 3 5 0x6c5b17bd6f001b17ad6f58000), c729t⟩
theorem c729tll_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tll.values = true := by
  decide +kernel
theorem c729tlr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tlr.values = true := by
  decide +kernel
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 875445) c729tll c729tlr (by decide +kernel) c729tll_closed c729tlr_closed
theorem c729trl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729trl.values = true := by
  decide +kernel
theorem c729trr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729trr.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1861762119127) c729trl c729trr (by decide +kernel) c729trl_closed c729trr_closed
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91133591) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 18307189547
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc80fd30c8f3c000030030f0031
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 18307197547
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc3c3fc0fcc3ff0cf3203f4c323cf00000c00c3c00c7c03
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 18310245567
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf323cf003130c8c3c000030000f033c
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0cc3f3cffcc3033bc03fc0c3c3
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 18316645567
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc8c320cc8f323cf0031000030030f0032
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3f03fc3c3ff0cc3ffc0c0c30c380cef00fcc3
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 18319845567
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x338c0330c8f3203c833c3cf003c000030030f0031
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff00fcc3f0cfc3c33f0ccc33c0ff03f30ffc3
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 18326245567
noncomputable def c735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0fff30fc03fc0cc3f3cc803130c8c3c00003003cf00ce
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  decide +kernel
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 18332645567
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0c3f00ff03f30cf3230c83323cf00000c00c3c00c40ce
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 18335845567
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0fff30c303fc0cc3f0338c323cc8f3c0000c3c00c7c03
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 18342245567
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000c3c00c40fe
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 18348645567
noncomputable def c739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc3230f80310000c3cf0f0c32
noncomputable def c739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f33fbcfef00fc3f
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tl.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 1) c739tr.values = true := by
  decide +kernel
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 18351845567
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000c3c00c40fe
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 18358245567
noncomputable def c741tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc3cf3f3c0ff0c3c00003000f03c3c
noncomputable def c741tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc8ff203f8f3200c433130c8cf2
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c741tll c741tlr
noncomputable def c741trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff30c3c3ff0fc030ff8ffefffbf03
noncomputable def c741trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c741t⟩
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tll.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tlr.values = true := by
  decide +kernel
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trl.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741trr.values = true := by
  decide +kernel
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 1) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 18364645567
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c323cc8f3c000030030f0031
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3f00ff03f30ffc3
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 18367845567
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc3c3fc0fcc3ff0c0fe30c8f323cf00000c00c3c00c7c03
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 18307045587
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xfff00cc3f00c400030f0c32
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 18390309207
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc320000031303400e
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 18390389207
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0fff30fc03fc0cc3f3cc8f3d30c8031000030030f40ce
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 18454245227
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc32000000c00c4c0e
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 18454245247
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc32000000c00c4c0e
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 18454245267
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0c3f00ff03f30cc0e0cc8f3200c8000003003130c8f0e
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 18454245287
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e0cc8f323038032000000c00c4c32
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc0c3f00c303fc0fcc3
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 18454245327
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc32000000c00c4c0e
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 18454245347
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc32000000c00c4c0e
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 18454245367
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc0c3f00ff03f30cc0e0cc8f3200c8000003003130c8f0e
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 18454245387
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30383323cc8032000000c00c4c32
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc0c3000fc03fc0fcc3
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 18454245447
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c31f0c7c3c000003c30f0031
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f303bc0ef00fc3f
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 18454245467
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc32000003c00c4c0e
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 18454245487
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc03f00cc3f30c800e000003c00c4c0e
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 18454245527
noncomputable def c758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc43313ff3cfc0ff3ffc03f0c3cf0f03c000000c000f0cfc
noncomputable def c758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcc0e33c8ff2f03bc3f
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c758t⟩
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  decide +kernel
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 18454245547
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303bc0330fc0f1000003c00c4c32
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 18454245567
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e3cc80f23038c32000003c00c4332
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3fc0c0c3f30ffc3
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 18454245587
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f030fc03fc0fcc330383323cc8031000003c30c8f0e
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 18457493207
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200000310034c0e
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 18486245227
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30fbc0330fc031000000c0330c32
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 18486245327
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfc0fff30fc03fc0cc3f30f8c323cc80cc000030000c4f3e
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 18486245367
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff30fcf3f030fc03fc0fcc330f83323cc803100000cc30c8f3e
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 18486245387
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f83323cc803200000cc00c4c32
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc0c3f00c303fc0fcc3
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 18486245467
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200000fc00c4c3e
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 18486245487
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fcc3200000fc00c4c3e
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 18486245527
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8cf2fff00310cc7cfc0ff00fc00003c033f0ffc
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30fbc3ef00c0ff
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 18486245547
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fc0ff33f8ffef00c3f130c83fc00000fc00c4c3e
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 18486245567
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3cc83f230f8c3200000fc00c4332
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3fc0c0c3f30ffc3
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 18486245587
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8f3230f8c3200000fc00c4332
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfc3c3fc0c0c3f30ffc3
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
