import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c1297M : Machine 4 := unpackMachine4 4662275217
noncomputable def c1297tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc4010000146e7100496209d47673000002751b9e411289000004012a960011d9cc09620004767300000000000c0096110048d3282584675234ca0aa589d476730
noncomputable def c1297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x25851d9d48125846751b2a7512a911d9d46144aa547675184025811d9d48144aa5476760f402581234e0450002400c4607400096e71181d44aa4476760f402585234e045
noncomputable def c1297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 164999758613005) c1297tll c1297tlr
noncomputable def c1297trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1880c76751d8e61129d9d48e9a960c00011d76a5831d9d475d9880c00011d8e44a7947673d48002476751b5e00001b9c41c09844a0001232644a7847673d48000976751762
noncomputable def c1297trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xaa5800474c9f2a962751d327c96209d48cc4f61129d9d479bd844a7673e97b0096146e7444c00009d45e427000003107240c00009c41c903009600003444c96200048cc4f
noncomputable def c1297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 426928339159299) c1297trl c1297trr
noncomputable def c1297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3213058) c1297tl c1297tr
noncomputable def c1297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x51d9c476751b9e75230048e751d00476751b76751b9c40031000040000c0000), (unpackWindows 8 3 6 0x44aa496202a960025825845844a000240000), c1297t⟩
theorem c1297tll_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tll.values = true := by
  decide +kernel
theorem c1297tlr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tlr.values = true := by
  decide +kernel
theorem c1297tl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 164999758613005) c1297tll c1297tlr (by decide +kernel) c1297tll_closed c1297tlr_closed
theorem c1297trl_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trl.values = true := by
  decide +kernel
theorem c1297trr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297trr.values = true := by
  decide +kernel
theorem c1297tr_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 426928339159299) c1297trl c1297trr (by decide +kernel) c1297trl_closed c1297trr_closed
theorem c1297t_closed : every (GhostNGram.checkLocal c1297M c1297S 2) c1297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3213058) c1297tl c1297tr (by decide +kernel) c1297tl_closed c1297tr_closed
noncomputable def c1297 : VerifiedNonhalting4 := ⟨c1297M,
  GhostNGram.check_neverHalts c1297M c1297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1297t_closed)⟩
noncomputable def c1298M : Machine 4 := unpackMachine4 5942275217
noncomputable def c1298tllll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x41d4794ce3ae212b800021b8eb888ae000086e3ae07184c0021b8e8800000000000180048e1a002132e2800004c79534e8e1729800021b8eb8
noncomputable def c1298tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x1a28480000020040093f1e54d6b080000a479535bc4222b811e5338eb81d25f4794ce3ae1729811e5338eb884ae04794ce3ae0000131e54d6b08
noncomputable def c1298tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 21329777804938936) c1298tllll c1298tlllr
noncomputable def c1298tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x123a4c79535f3740093e6e3b084b50024fb38ec212d400012ce3b0848500004ca9ad5e1f4000126e3b084851238c04371d82640091c109973035000004a9a748094000012a6b5202500004800610707602e1a0000008010000000000c200448e1a00000140d00004cd6e907074000012a6b74851
noncomputable def c1298tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 86168313951946753) c1298tlll c1298tllr
noncomputable def c1298tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x7cb9480086e0474a4457299c7950174b9480086e04744c257299c795017cb94ca671e540602e53299c795013f095ca671e5404a445610dc795011309584371e5404fc25610dc795017cb9484371e540400979299c760e9123a4ca671e53e5d2e5210dc7950180b9484371e5405d2e53299c79501
noncomputable def c1298tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x338ec109094c05c00004363657017000010d8d870d140000426260000000061038080000135ba40e0230991000010d8d8fc2571e533811d80b94c794ce04744c2571e533811d74b94c794ce04744c2560021b811d3f09580086e0474a44560021b811d7cb94c794ce0474a44571e533811d
noncomputable def c1298tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 144930063666348317) c1298tlrl c1298tlrr
noncomputable def c1298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 2278912647401) c1298tll c1298tlr
noncomputable def c1298trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x522338f2a6ab800984ce3ca9aae127e1338f2a6ab849f846e3ca9aae57017338f299a98009846e3ca9aae005221b8f2a6aba4be5cce3ca66a620e97338f299a99e3a5cce3ca66a6530171b8f299a9883a5c6e3ca66a678e971b8f299a9a4be5c6e3ca66a6570171b8f299a994c05cce3ca66a6
noncomputable def c1298trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x88ae000001171bd72980000045c6f84ae000001171bc7184c00004444f000004760e4a09c000131d82d3e3b1238c00084d317d5c05c000001a1330991000000684d4c05c000001a130000037481c480c0091cce3ca9b261c345000000480c000000c207120300000476084480c0091c000031a13
noncomputable def c1298trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 1292310180594) c1298trll c1298trlr
noncomputable def c1298trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0xa1b8ec2239c000211e54d74d70025e479535d35e12b80ce3ca5ccf88ae01b8f29733d72980ce3ca5ccf88ae0338f29733d729806e3ca5ccf127e14a671d5b0c01489299c756c30052204371d5b0c0091d2a6b792930026104371d5b0c49f8410dc756c3002614a671d5b0e12b806e3ca5ccf
noncomputable def c1298trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 5 16 0x1d25f338f2974dc01074ce3ca5d3712f1d338f2974dc4bc746e3ca5d37570174a671d4cac010746e3ca5d371d25f1b8f2974de4be5d299c7532b20e974a671d4cade3a5d299c7532b5301704371d4cac83a5c10dc7532b78e9704371d4cae4be5c10dc7532b5701704371d4cad4c05d299c7532b
noncomputable def c1298trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 2804138674407) c1298trrl c1298trrr
noncomputable def c1298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 2275884758135) c1298trl c1298trr
noncomputable def c1298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 160283409537634) c1298tl c1298tr
noncomputable def c1298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 7 0x8f2a6b38f28dc795299c7086e3ca9ade3ca66ce3b0371d84d6e900043600213000c20000100000600000), (unpackWindows 33 3 7 0x2474900522093f0800985115c084ae02e53007497c004bc12f1d0020e95c05ca602e92f973c74b883a5c5222b3f0958984ae02e52f972974b948e3098c26440049f1238c000050000200048e123868e1a280001200000), c1298t⟩
theorem c1298tllll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tllll.values = true := by
  decide +kernel
theorem c1298tlllr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlllr.values = true := by
  decide +kernel
theorem c1298tlll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 21329777804938936) c1298tllll c1298tlllr (by decide +kernel) c1298tllll_closed c1298tlllr_closed
theorem c1298tllr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tllr.values = true := by
  decide +kernel
theorem c1298tll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 86168313951946753) c1298tlll c1298tllr (by decide +kernel) c1298tlll_closed c1298tllr_closed
theorem c1298tlrl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlrl.values = true := by
  decide +kernel
theorem c1298tlrr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlrr.values = true := by
  decide +kernel
theorem c1298tlr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 144930063666348317) c1298tlrl c1298tlrr (by decide +kernel) c1298tlrl_closed c1298tlrr_closed
theorem c1298tl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 2278912647401) c1298tll c1298tlr (by decide +kernel) c1298tll_closed c1298tlr_closed
theorem c1298trll_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trll.values = true := by
  decide +kernel
theorem c1298trlr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trlr.values = true := by
  decide +kernel
theorem c1298trl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 1292310180594) c1298trll c1298trlr (by decide +kernel) c1298trll_closed c1298trlr_closed
theorem c1298trrl_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trrl.values = true := by
  decide +kernel
theorem c1298trrr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trrr.values = true := by
  decide +kernel
theorem c1298trr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 2804138674407) c1298trrl c1298trrr (by decide +kernel) c1298trrl_closed c1298trrr_closed
theorem c1298tr_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 2275884758135) c1298trl c1298trr (by decide +kernel) c1298trl_closed c1298trr_closed
theorem c1298t_closed : every (GhostNGram.checkLocal c1298M c1298S 2) c1298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 160283409537634) c1298tl c1298tr (by decide +kernel) c1298tl_closed c1298tr_closed
noncomputable def c1298 : VerifiedNonhalting4 := ⟨c1298M,
  GhostNGram.check_neverHalts c1298M c1298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1298t_closed)⟩
noncomputable def c1299M : Machine 4 := unpackMachine4 8502275217
noncomputable def c1299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc073001cf0043cf0cc3c00cf0cf3c0c330cf0c00330cc0c00030300c030300f0c030f0
noncomputable def c1299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcd0fc373f0d0cc37300dcf037330d00f043cc1cf30730c10030430c10330733c1
noncomputable def c1299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212737) c1299tll c1299tlr
noncomputable def c1299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf33330ccc33333cf8033e30cf8c033300f8033203cc803cdcc3373ccd30f34cc3e
noncomputable def c1299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ccfc033c0ccf33c3ccc0f30c3c00cf0303f000f3003cc3f3033ccccf30003f0c0f
noncomputable def c1299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1299trl c1299trr
noncomputable def c1299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c1299tl c1299tr
noncomputable def c1299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1299t⟩
theorem c1299tll_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tll.values = true := by
  decide +kernel
theorem c1299tlr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tlr.values = true := by
  decide +kernel
theorem c1299tl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212737) c1299tll c1299tlr (by decide +kernel) c1299tll_closed c1299tlr_closed
theorem c1299trl_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299trl.values = true := by
  decide +kernel
theorem c1299trr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299trr.values = true := by
  decide +kernel
theorem c1299tr_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1299trl c1299trr (by decide +kernel) c1299trl_closed c1299trr_closed
theorem c1299t_closed : every (GhostNGram.checkLocal c1299M c1299S 2) c1299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c1299tl c1299tr (by decide +kernel) c1299tl_closed c1299tr_closed
noncomputable def c1299 : VerifiedNonhalting4 := ⟨c1299M,
  GhostNGram.check_neverHalts c1299M c1299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1299t_closed)⟩
noncomputable def c1300M : Machine 4 := unpackMachine4 9782275217
noncomputable def c1300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f010cc07330100c043c01cf004c3010c0043cf0cf3c030f0000c000f0cc3c33001
noncomputable def c1300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3373ccd0fc34330dccc373f0d0f034300dcc03403c1cc3073cc1ccf073c0d
noncomputable def c1300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1300tll c1300tlr
noncomputable def c1300trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc333300cccc3330cf80c3e330f8cf3e000f8033203cc83c3230f340c32cf0c8c03e
noncomputable def c1300trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f0ccfc033ccf0f0033cc0cf3303cc3f33003c0cf3003ccc0f3333ccc30f
noncomputable def c1300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c1300trl c1300trr
noncomputable def c1300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1300tl c1300tr
noncomputable def c1300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1300t⟩
theorem c1300tll_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tll.values = true := by
  decide +kernel
theorem c1300tlr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tlr.values = true := by
  decide +kernel
theorem c1300tl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1300tll c1300tlr (by decide +kernel) c1300tll_closed c1300tlr_closed
theorem c1300trl_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300trl.values = true := by
  decide +kernel
theorem c1300trr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300trr.values = true := by
  decide +kernel
theorem c1300tr_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c1300trl c1300trr (by decide +kernel) c1300trl_closed c1300trr_closed
theorem c1300t_closed : every (GhostNGram.checkLocal c1300M c1300S 2) c1300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1300tl c1300tr (by decide +kernel) c1300tl_closed c1300tr_closed
noncomputable def c1300 : VerifiedNonhalting4 := ⟨c1300M,
  GhostNGram.check_neverHalts c1300M c1300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1300t_closed)⟩
noncomputable def c1301M : Machine 4 := unpackMachine4 11062275217
noncomputable def c1301tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x190e0935b13b1d7dad6c4ec75f6b5a93acb4d026a4eb2d3535a93acb4dadbe00131d40048064b1d0000000c805367800050d7a92000080400000001804d9e02762a2b6f809d8e0fe1e000080409b13b1d3d
noncomputable def c1301tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xad6bd64eb6c09af593adb4d6bd64eb6eb6d009d647ad6c0277ecd36d009d6470013d64eb6c09b00037930000321d20edfc0000793ad6c4eb27aadfc0004ebe026c4eb27a935b13ac9eab3d4000120d35b009dfb3
noncomputable def c1301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089423683238) c1301tl c1301tr
noncomputable def c1301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x4e93ac00c800100018000), (unpackWindows 12 3 5 0xadbf6fe2b5b26b6026d5ad535a81354d9f67a80048000), c1301t⟩
theorem c1301tl_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tl.values = true := by
  decide +kernel
theorem c1301tr_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301tr.values = true := by
  decide +kernel
theorem c1301t_closed : every (GhostNGram.checkLocal c1301M c1301S 2) c1301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089423683238) c1301tl c1301tr (by decide +kernel) c1301tl_closed c1301tr_closed
noncomputable def c1301 : VerifiedNonhalting4 := ⟨c1301M,
  GhostNGram.check_neverHalts c1301M c1301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1301t_closed)⟩
noncomputable def c1302M : Machine 4 := unpackMachine4 16182275217
noncomputable def c1302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03400c1c0304300d3c3c3f0f0000c030f0cc3c33001
noncomputable def c1302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf37c3cd0cf3733cd00f3703cdccc34f30dfcc34c3cd
noncomputable def c1302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1302tll c1302tlr
noncomputable def c1302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccc033303cfc0f3f0cc8c03e00ccb033230ccbc03e
noncomputable def c1302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fc00ffc03fcc0ffcf3ccfcf3333cfccf30f3cffcf3
noncomputable def c1302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199923) c1302trl c1302trr
noncomputable def c1302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1302tl c1302tr
noncomputable def c1302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1302t⟩
theorem c1302tll_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tll.values = true := by
  decide +kernel
theorem c1302tlr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tlr.values = true := by
  decide +kernel
theorem c1302tl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1302tll c1302tlr (by decide +kernel) c1302tll_closed c1302tlr_closed
theorem c1302trl_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trl.values = true := by
  decide +kernel
theorem c1302trr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302trr.values = true := by
  decide +kernel
theorem c1302tr_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199923) c1302trl c1302trr (by decide +kernel) c1302trl_closed c1302trr_closed
theorem c1302t_closed : every (GhostNGram.checkLocal c1302M c1302S 2) c1302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1302tl c1302tr (by decide +kernel) c1302tl_closed c1302tr_closed
noncomputable def c1302 : VerifiedNonhalting4 := ⟨c1302M,
  GhostNGram.check_neverHalts c1302M c1302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1302t_closed)⟩
noncomputable def c1303M : Machine 4 := unpackMachine4 21302275217
noncomputable def c1303tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc33ff003fc033f0ccfc0cff000fc03cf0cf3c330f0000c030f0033c0c3f0
noncomputable def c1303tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf34c3cdcc3343f0dcfc373ccd0cc373fc1cc0340fc10030403c10ff07330d
noncomputable def c1303tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208897) c1303tll c1303tlr
noncomputable def c1303trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fcccff3033ccc033303ccccf303cf80f32300fb3fcd03f34cfcd00cc8cf3e
noncomputable def c1303trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ffccfff30ffc03ffc0ffc0fffc33fcc0ff033fc00ff30cfccf3fc03fcccff
noncomputable def c1303tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c1303trl c1303trr
noncomputable def c1303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1303tl c1303tr
noncomputable def c1303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1303t⟩
theorem c1303tll_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tll.values = true := by
  decide +kernel
theorem c1303tlr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tlr.values = true := by
  decide +kernel
theorem c1303tl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208897) c1303tll c1303tlr (by decide +kernel) c1303tll_closed c1303tlr_closed
theorem c1303trl_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trl.values = true := by
  decide +kernel
theorem c1303trr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303trr.values = true := by
  decide +kernel
theorem c1303tr_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c1303trl c1303trr (by decide +kernel) c1303trl_closed c1303trr_closed
theorem c1303t_closed : every (GhostNGram.checkLocal c1303M c1303S 2) c1303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1303tl c1303tr (by decide +kernel) c1303tl_closed c1303tr_closed
noncomputable def c1303 : VerifiedNonhalting4 := ⟨c1303M,
  GhostNGram.check_neverHalts c1303M c1303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1303t_closed)⟩
noncomputable def c1304M : Machine 4 := unpackMachine4 22582275217
noncomputable def c1304tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10f30730010030430c1033c03cf0000c030f0cc3c33cf0
noncomputable def c1304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cdcf337330d0fc373f0dccf07300d00f04c3c10cf04330d
noncomputable def c1304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212161) c1304tll c1304tlr
noncomputable def c1304trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3e300cc033e30cf80f3e0fccb3f3230f34033203cc8c03e
noncomputable def c1304trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cff333fc00ffc03fc0cff300fcc33f033ccccf330fcccf3f
noncomputable def c1304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1304trl c1304trr
noncomputable def c1304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1304tl c1304tr
noncomputable def c1304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1304t⟩
theorem c1304tll_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tll.values = true := by
  decide +kernel
theorem c1304tlr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tlr.values = true := by
  decide +kernel
theorem c1304tl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212161) c1304tll c1304tlr (by decide +kernel) c1304tll_closed c1304tlr_closed
theorem c1304trl_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trl.values = true := by
  decide +kernel
theorem c1304trr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304trr.values = true := by
  decide +kernel
theorem c1304tr_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1304trl c1304trr (by decide +kernel) c1304trl_closed c1304trr_closed
theorem c1304t_closed : every (GhostNGram.checkLocal c1304M c1304S 2) c1304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1304tl c1304tr (by decide +kernel) c1304tl_closed c1304tr_closed
noncomputable def c1304 : VerifiedNonhalting4 := ⟨c1304M,
  GhostNGram.check_neverHalts c1304M c1304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1304t_closed)⟩
noncomputable def c1305M : Machine 4 := unpackMachine4 23862275217
noncomputable def c1305tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cdcc33403cd0cc340fc1cc0343f0dcc0043ff0cffc330f0000c030f003fc000c1
noncomputable def c1305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f230fc833f2cc3c80f320c3c803f23ff343fcdcff340fcdccf34f3cd33f340332
noncomputable def c1305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1305tll c1305tlr
noncomputable def c1305trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff303fcccff3033ccc033303ccc3f303ff8fff2300f83ff203fc8cff2cffc8cffe
noncomputable def c1305trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffff3ffc3fffc3fffc3ff03ffccfffc0fffc0ff00fff00ff300fc00ff303fcc3ff
noncomputable def c1305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1305trl c1305trr
noncomputable def c1305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c1305tl c1305tr
noncomputable def c1305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xfcc3300), c1305t⟩
theorem c1305tll_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tll.values = true := by
  decide +kernel
theorem c1305tlr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tlr.values = true := by
  decide +kernel
theorem c1305tl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1305tll c1305tlr (by decide +kernel) c1305tll_closed c1305tlr_closed
theorem c1305trl_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trl.values = true := by
  decide +kernel
theorem c1305trr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305trr.values = true := by
  decide +kernel
theorem c1305tr_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1305trl c1305trr (by decide +kernel) c1305trl_closed c1305trr_closed
theorem c1305t_closed : every (GhostNGram.checkLocal c1305M c1305S 2) c1305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c1305tl c1305tr (by decide +kernel) c1305tl_closed c1305tr_closed
noncomputable def c1305 : VerifiedNonhalting4 := ⟨c1305M,
  GhostNGram.check_neverHalts c1305M c1305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1305t_closed)⟩
noncomputable def c1306M : Machine 4 := unpackMachine4 25142275217
noncomputable def c1306tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00d0cc3400c1cc034f00d3c3c3f0f0000c030f0cc3c33001
noncomputable def c1306tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3cd00cc833cdccf34f3cd00f34c3cdcc334f0cdfc337c3cd
noncomputable def c1306tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1306tll c1306tlr
noncomputable def c1306trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f330fccf0f3fc3cc0cf3303cc30f3f00f8c033f00cf30f3
noncomputable def c1306trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fc00ffc03fcc0fffcfccc03f0cfcf33f33cfcfc03f
noncomputable def c1306tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1306trl c1306trr
noncomputable def c1306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1306tl c1306tr
noncomputable def c1306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1306t⟩
theorem c1306tll_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tll.values = true := by
  decide +kernel
theorem c1306tlr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tlr.values = true := by
  decide +kernel
theorem c1306tl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1306tll c1306tlr (by decide +kernel) c1306tll_closed c1306tlr_closed
theorem c1306trl_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trl.values = true := by
  decide +kernel
theorem c1306trr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306trr.values = true := by
  decide +kernel
theorem c1306tr_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1306trl c1306trr (by decide +kernel) c1306trl_closed c1306trr_closed
theorem c1306t_closed : every (GhostNGram.checkLocal c1306M c1306S 2) c1306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1306tl c1306tr (by decide +kernel) c1306tl_closed c1306tr_closed
noncomputable def c1306 : VerifiedNonhalting4 := ⟨c1306M,
  GhostNGram.check_neverHalts c1306M c1306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1306t_closed)⟩
noncomputable def c1307M : Machine 4 := unpackMachine4 825475217
noncomputable def c1307tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300d033043cc1cf30430c1000c330010030730c1
noncomputable def c1307tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf3300ccc0f3033cc033eccc340332300f8c33e
noncomputable def c1307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1307tl c1307tr
noncomputable def c1307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1307t⟩
theorem c1307tl_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tl.values = true := by
  decide +kernel
theorem c1307tr_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307tr.values = true := by
  decide +kernel
theorem c1307t_closed : every (GhostNGram.checkLocal c1307M c1307S 2) c1307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1307tl c1307tr (by decide +kernel) c1307tl_closed c1307tr_closed
noncomputable def c1307 : VerifiedNonhalting4 := ⟨c1307M,
  GhostNGram.check_neverHalts c1307M c1307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1307t_closed)⟩
noncomputable def c1308M : Machine 4 := unpackMachine4 8508675217
noncomputable def c1308tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0c0cc300f0c33030000c0c0300c0c00c30
noncomputable def c1308tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3073f01003073c010fcc33f30cc0073301
noncomputable def c1308tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3888) c1308tlll c1308tllr
noncomputable def c1308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3340ccd3333430cd00334c0cdcc3343f0d0cc37330dcc0340cc1cf30733c1cf0373f0d
noncomputable def c1308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209089) c1308tll c1308tlr
noncomputable def c1308trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330fb3cf2300f80cf200cc830f2cc3c83cf2
noncomputable def c1308trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cccf33303cccc3330cf8cf3e300ccc333
noncomputable def c1308trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1308trll c1308trlr
noncomputable def c1308trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3ccf0f00f3c0f0fc0c3cc30fc3c3ccc0f0303f0c0fc003c03f330fcc000f3003c030f
noncomputable def c1308tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1308trl c1308trr
noncomputable def c1308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c1308tl c1308tr
noncomputable def c1308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1308t⟩
theorem c1308tlll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlll.values = true := by
  decide +kernel
theorem c1308tllr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tllr.values = true := by
  decide +kernel
theorem c1308tll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3888) c1308tlll c1308tllr (by decide +kernel) c1308tlll_closed c1308tllr_closed
theorem c1308tlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tlr.values = true := by
  decide +kernel
theorem c1308tl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209089) c1308tll c1308tlr (by decide +kernel) c1308tll_closed c1308tlr_closed
theorem c1308trll_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trll.values = true := by
  decide +kernel
theorem c1308trlr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trlr.values = true := by
  decide +kernel
theorem c1308trl_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1308trll c1308trlr (by decide +kernel) c1308trll_closed c1308trlr_closed
theorem c1308trr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308trr.values = true := by
  decide +kernel
theorem c1308tr_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1308trl c1308trr (by decide +kernel) c1308trl_closed c1308trr_closed
theorem c1308t_closed : every (GhostNGram.checkLocal c1308M c1308S 2) c1308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c1308tl c1308tr (by decide +kernel) c1308tl_closed c1308tr_closed
noncomputable def c1308 : VerifiedNonhalting4 := ⟨c1308M,
  GhostNGram.check_neverHalts c1308M c1308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1308t_closed)⟩
noncomputable def c1309M : Machine 4 := unpackMachine4 21308675217
noncomputable def c1309tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f073001003043ff003fc0cff0cffc033f000fc0c3f00f3c000300c3c330f0cf3c333f0
noncomputable def c1309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcdccf340fcd00f343ccdcf334c3cd0c3343f0dcfc34330dcff07300dccc3730cd
noncomputable def c1309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1309tll c1309tlr
noncomputable def c1309trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fccccf300fccc0f333cf8c033033ccc03e0f3cb3cf2cc3c8033203cc830f2033c80f3e
noncomputable def c1309trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff03fff0fffc0ffcccff00ffcc3ff033ff00ff303fccf3f300fcc33f003ff0cff
noncomputable def c1309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53235) c1309trl c1309trr
noncomputable def c1309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212941) c1309tl c1309tr
noncomputable def c1309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1309t⟩
theorem c1309tll_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tll.values = true := by
  decide +kernel
theorem c1309tlr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tlr.values = true := by
  decide +kernel
theorem c1309tl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1309tll c1309tlr (by decide +kernel) c1309tll_closed c1309tlr_closed
theorem c1309trl_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trl.values = true := by
  decide +kernel
theorem c1309trr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309trr.values = true := by
  decide +kernel
theorem c1309tr_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53235) c1309trl c1309trr (by decide +kernel) c1309trl_closed c1309trr_closed
theorem c1309t_closed : every (GhostNGram.checkLocal c1309M c1309S 2) c1309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212941) c1309tl c1309tr (by decide +kernel) c1309tl_closed c1309tr_closed
noncomputable def c1309 : VerifiedNonhalting4 := ⟨c1309M,
  GhostNGram.check_neverHalts c1309M c1309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1309t_closed)⟩
noncomputable def c1310M : Machine 4 := unpackMachine4 831875217
noncomputable def c1310tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03efc034330d00ccb300d000c3300100304f00d
noncomputable def c1310tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ccf0f3fc3cc30f3300cfc033303cf30f3
noncomputable def c1310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1310tl c1310tr
noncomputable def c1310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1310t⟩
theorem c1310tl_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tl.values = true := by
  decide +kernel
theorem c1310tr_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310tr.values = true := by
  decide +kernel
theorem c1310t_closed : every (GhostNGram.checkLocal c1310M c1310S 2) c1310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1310tl c1310tr (by decide +kernel) c1310tl_closed c1310tr_closed
noncomputable def c1310 : VerifiedNonhalting4 := ⟨c1310M,
  GhostNGram.check_neverHalts c1310M c1310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1310t_closed)⟩
noncomputable def c1311M : Machine 4 := unpackMachine4 774291497
noncomputable def c1311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x304cc100f3c01fc070f00fc333000c303003c33f0
noncomputable def c1311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc0f30c38f0e30ccf0d0ccbfc10f04fc13034c0e
noncomputable def c1311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1311tl c1311tr
noncomputable def c1311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1311t⟩
theorem c1311tl_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tl.values = true := by
  decide +kernel
theorem c1311tr_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311tr.values = true := by
  decide +kernel
theorem c1311t_closed : every (GhostNGram.checkLocal c1311M c1311S 1) c1311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1311tl c1311tr (by decide +kernel) c1311tl_closed c1311tr_closed
noncomputable def c1311 : VerifiedNonhalting4 := ⟨c1311M,
  GhostNGram.check_neverHalts c1311M c1311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1311t_closed)⟩
noncomputable def c1312M : Machine 4 := unpackMachine4 790291497
noncomputable def c1312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccc0f33c383323038c3330340c1f307c0100c003cfc04f0d
noncomputable def c1312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1312t⟩
theorem c1312t_closed : every (GhostNGram.checkLocal c1312M c1312S 1) c1312t.values = true := by
  decide +kernel
noncomputable def c1312 : VerifiedNonhalting4 := ⟨c1312M,
  GhostNGram.check_neverHalts c1312M c1312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1312t_closed)⟩
noncomputable def c1313M : Machine 4 := unpackMachine4 793491497
noncomputable def c1313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf330ccf333038f0d0cc8f0e00340c1f307c0100c003cfc04c0d
noncomputable def c1313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1313t⟩
theorem c1313t_closed : every (GhostNGram.checkLocal c1313M c1313S 1) c1313t.values = true := by
  decide +kernel
noncomputable def c1313 : VerifiedNonhalting4 := ⟨c1313M,
  GhostNGram.check_neverHalts c1313M c1313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1313t_closed)⟩
noncomputable def c1314M : Machine 4 := unpackMachine4 796691497
noncomputable def c1314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccc0e0cc800e3c38f0df304c0dfc0403000f3c010304032
noncomputable def c1314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1314t⟩
theorem c1314t_closed : every (GhostNGram.checkLocal c1314M c1314S 1) c1314t.values = true := by
  decide +kernel
noncomputable def c1314 : VerifiedNonhalting4 := ⟨c1314M,
  GhostNGram.check_neverHalts c1314M c1314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1314t_closed)⟩
noncomputable def c1315M : Machine 4 := unpackMachine4 806291497
noncomputable def c1315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0dff04c0df0340c1fcf3c01fc07cc1
noncomputable def c1315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1315tll c1315tlr
noncomputable def c1315trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e30fbc3e3cfbfcd3337ccd3f34332
noncomputable def c1315trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcc0f3f0ccf33fccccf3
noncomputable def c1315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1315trl c1315trr
noncomputable def c1315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1315tl c1315tr
noncomputable def c1315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1315t⟩
theorem c1315tll_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tll.values = true := by
  decide +kernel
theorem c1315tlr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tlr.values = true := by
  decide +kernel
theorem c1315tl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1315tll c1315tlr (by decide +kernel) c1315tll_closed c1315tlr_closed
theorem c1315trl_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trl.values = true := by
  decide +kernel
theorem c1315trr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315trr.values = true := by
  decide +kernel
theorem c1315tr_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1315trl c1315trr (by decide +kernel) c1315trl_closed c1315trr_closed
theorem c1315t_closed : every (GhostNGram.checkLocal c1315M c1315S 1) c1315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1315tl c1315tr (by decide +kernel) c1315tl_closed c1315tr_closed
noncomputable def c1315 : VerifiedNonhalting4 := ⟨c1315M,
  GhostNGram.check_neverHalts c1315M c1315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1315t_closed)⟩
noncomputable def c1316M : Machine 4 := unpackMachine4 825491497
noncomputable def c1316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc333cccc3e03343323cf8c0d0307cc1f0040300cc003cfc04f0d
noncomputable def c1316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1316t⟩
theorem c1316t_closed : every (GhostNGram.checkLocal c1316M c1316S 1) c1316t.values = true := by
  decide +kernel
noncomputable def c1316 : VerifiedNonhalting4 := ⟨c1316M,
  GhostNGram.check_neverHalts c1316M c1316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1316t_closed)⟩
noncomputable def c1317M : Machine 4 := unpackMachine4 828691497
noncomputable def c1317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307f3cf007f01f0f033c00c003c30f0f3c
noncomputable def c1317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbccd3f37fcd3c37f0dff04c0df034ccd
noncomputable def c1317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1317tll c1317tlr
noncomputable def c1317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffbcfe0ff8ffefcf80fe30fbc3e3cf8cfe
noncomputable def c1317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3f3cc3f33fcc0f3f0ccf33fccccf3
noncomputable def c1317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1317trl c1317trr
noncomputable def c1317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1317tl c1317tr
noncomputable def c1317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1317t⟩
theorem c1317tll_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tll.values = true := by
  decide +kernel
theorem c1317tlr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tlr.values = true := by
  decide +kernel
theorem c1317tl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1317tll c1317tlr (by decide +kernel) c1317tll_closed c1317tlr_closed
theorem c1317trl_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317trl.values = true := by
  decide +kernel
theorem c1317trr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317trr.values = true := by
  decide +kernel
theorem c1317tr_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1317trl c1317trr (by decide +kernel) c1317trl_closed c1317trr_closed
theorem c1317t_closed : every (GhostNGram.checkLocal c1317M c1317S 1) c1317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1317tl c1317tr (by decide +kernel) c1317tl_closed c1317tr_closed
noncomputable def c1317 : VerifiedNonhalting4 := ⟨c1317M,
  GhostNGram.check_neverHalts c1317M c1317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1317t_closed)⟩
noncomputable def c1318M : Machine 4 := unpackMachine4 17414315217
noncomputable def c1318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c13f073f00304cc103c30f000c3030ccc03f0
noncomputable def c1318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcf0e03cc03f3cc8c0e3c34c320cc830e
noncomputable def c1318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c1318tl c1318tr
noncomputable def c1318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1318t⟩
theorem c1318tl_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tl.values = true := by
  decide +kernel
theorem c1318tr_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318tr.values = true := by
  decide +kernel
theorem c1318t_closed : every (GhostNGram.checkLocal c1318M c1318S 1) c1318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c1318tl c1318tr (by decide +kernel) c1318tl_closed c1318tr_closed
noncomputable def c1318 : VerifiedNonhalting4 := ⟨c1318M,
  GhostNGram.check_neverHalts c1318M c1318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1318t_closed)⟩
noncomputable def c1319M : Machine 4 := unpackMachine4 2051131237
noncomputable def c1319tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc30ff0c0fc0f3f0fcfc0f0f0fc3c000f0000c30030c03c003f0
noncomputable def c1319tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c33cf0cf0c300f0cc3c30030cc0c33000cfffc0000cf0030c30c
noncomputable def c1319tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1319tlll c1319tllr
noncomputable def c1319tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f33cfcc3cf33f3cc03f3003ccc0f30f0ccc0333c0ccfc333c3cc
noncomputable def c1319tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1c3f0703c130f07c3c130307c0c1fff3000c1c030403c1
noncomputable def c1319tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c1319tlrl c1319tlrr
noncomputable def c1319tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1319tll c1319tlr
noncomputable def c1319trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff4f3fd3fcf7ff3d0cff7f33d0fcf7333df3f04333d3ccf73f3d
noncomputable def c1319trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333323ccc8c332f0cc83332ffff403320fff73ffd3fff70332
noncomputable def c1319trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1319trll c1319trlr
noncomputable def c1319trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333cfccf3ffcc80cf3c33cc3f32cfcc8cf3203ccb0f32f3cc8ff32
noncomputable def c1319trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccfff33fcccf0f33f3ccf0333f0ccfcf3ccfcf3ff3cccccf
noncomputable def c1319trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c1319trrl c1319trrr
noncomputable def c1319tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1319trl c1319trr
noncomputable def c1319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c1319tl c1319tr
noncomputable def c1319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1319t⟩
theorem c1319tlll_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tlll.values = true := by
  decide +kernel
theorem c1319tllr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tllr.values = true := by
  decide +kernel
theorem c1319tll_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1319tlll c1319tllr (by decide +kernel) c1319tlll_closed c1319tllr_closed
theorem c1319tlrl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tlrl.values = true := by
  decide +kernel
theorem c1319tlrr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tlrr.values = true := by
  decide +kernel
theorem c1319tlr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c1319tlrl c1319tlrr (by decide +kernel) c1319tlrl_closed c1319tlrr_closed
theorem c1319tl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1319tll c1319tlr (by decide +kernel) c1319tll_closed c1319tlr_closed
theorem c1319trll_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trll.values = true := by
  decide +kernel
theorem c1319trlr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trlr.values = true := by
  decide +kernel
theorem c1319trl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1319trll c1319trlr (by decide +kernel) c1319trll_closed c1319trlr_closed
theorem c1319trrl_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trrl.values = true := by
  decide +kernel
theorem c1319trrr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trrr.values = true := by
  decide +kernel
theorem c1319trr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c1319trrl c1319trrr (by decide +kernel) c1319trrl_closed c1319trrr_closed
theorem c1319tr_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1319trl c1319trr (by decide +kernel) c1319trl_closed c1319trr_closed
theorem c1319t_closed : every (GhostNGram.checkLocal c1319M c1319S 2) c1319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c1319tl c1319tr (by decide +kernel) c1319tl_closed c1319tr_closed
noncomputable def c1319 : VerifiedNonhalting4 := ⟨c1319M,
  GhostNGram.check_neverHalts c1319M c1319S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1319t_closed)⟩
noncomputable def c1320M : Machine 4 := unpackMachine4 3331131237
noncomputable def c1320tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30700c13c33030cccc333f0cc30030f0f0fc3c030f0000c30030cc3c3c00c
noncomputable def c1320tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fdf0ff403fd3ccf7f33dc0ff7c33d0ccf7033df0304033d30cf7333d
noncomputable def c1320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49345) c1320tll c1320tlr
noncomputable def c1320trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3c33ccf3320cccb3332fcccb033230ccbf3fdccff4f3fd00ccbc332
noncomputable def c1320trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33ffcf30333f3cf3f33cc3cf33f3cf0ccf
noncomputable def c1320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52467) c1320trl c1320trr
noncomputable def c1320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1320tl c1320tr
noncomputable def c1320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1320t⟩
theorem c1320tll_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tll.values = true := by
  decide +kernel
theorem c1320tlr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tlr.values = true := by
  decide +kernel
theorem c1320tl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49345) c1320tll c1320tlr (by decide +kernel) c1320tll_closed c1320tlr_closed
theorem c1320trl_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trl.values = true := by
  decide +kernel
theorem c1320trr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320trr.values = true := by
  decide +kernel
theorem c1320tr_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52467) c1320trl c1320trr (by decide +kernel) c1320trl_closed c1320trr_closed
theorem c1320t_closed : every (GhostNGram.checkLocal c1320M c1320S 2) c1320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1320tl c1320tr (by decide +kernel) c1320tl_closed c1320tr_closed
noncomputable def c1320 : VerifiedNonhalting4 := ⟨c1320M,
  GhostNGram.check_neverHalts c1320M c1320S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1320t_closed)⟩
noncomputable def c1321M : Machine 4 := unpackMachine4 16131131237
noncomputable def c1321tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333d3ccf7f0cc00307c0c1fc3c3c00c000c300303c3c0f0cc
noncomputable def c1321tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cf30f3fcfcff00cc8f3320cff4f3fdfcff7f332
noncomputable def c1321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c1321tl c1321tr
noncomputable def c1321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c1321t⟩
theorem c1321tl_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tl.values = true := by
  decide +kernel
theorem c1321tr_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321tr.values = true := by
  decide +kernel
theorem c1321t_closed : every (GhostNGram.checkLocal c1321M c1321S 2) c1321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c1321tl c1321tr (by decide +kernel) c1321tl_closed c1321tr_closed
noncomputable def c1321 : VerifiedNonhalting4 := ⟨c1321M,
  GhostNGram.check_neverHalts c1321M c1321S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1321t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
