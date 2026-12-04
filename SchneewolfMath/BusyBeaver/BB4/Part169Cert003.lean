import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c96M : Machine 4 := unpackMachine4 8906245537
noncomputable def c96tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x30b2f5da2e48b5001266a01462ed16eb02ac049c7ab80002ea11a140016f5d425400000000600000108d06000000b8e06000a288a24e68
noncomputable def c96tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8b50012c76859195e0772085195e0772073484b47b2858e6cdebb144b3aed17f08833aed17f080a56cdebb1484e6cdebb14
noncomputable def c96tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10791899996900) c96tlll c96tllr
noncomputable def c96tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x4b068bf833930b303b73199d0b03b731914968bf83390a2a8b74a6100006830a0100007030a0100151272a290a54e3d8ac1
noncomputable def c96tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x1508d140e7314963af510a280000c020014000140e7314933af5158e5a3d8b4984e5a3d8b492b14933af512b14963af51
noncomputable def c96tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9004008833849) c96tlrl c96tlrr
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 199169) c96tll c96tlr
noncomputable def c96trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8b50009b4d22ac04915c8a0a548a2609e8b5c01298ce8b5000950720a2aea130360a28897343aaf300003c4a1462f5d5886
noncomputable def c96trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x30b2cde8d768306ed19cfe4b3af5d8546833af5d854673144b4a8f658e55e0a4ee84e55e0a4ee2b1449ca8f64b06ed19cfe
noncomputable def c96trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 1414903471326) c96trll c96trlr
noncomputable def c96trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0xa8a000024279878000120300008971c170a28009221b8b5c012998e59195d9917a85195d9917a73484ab958214180001203
noncomputable def c96trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x8d204abc1678b5c4abb3332b155d9bd5f73155d9bd5faf30009567b00144912e2b60b800938471468491445fa52800968af
noncomputable def c96trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 11641508865063) c96trrl c96trrr
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 10791858113910) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5562569742) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 2 7 0x15e0b37af5d5766ed112d04ab228aea1127089700484912e3908d0024000), (unpackWindows 23 2 7 0x22d78b51cd283392ceaf321465919cc52b1674283052c184e56392ac0c2c14945180a5428a0014000), c96t⟩
theorem c96tlll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlll.values = true := by
  decide +kernel
theorem c96tllr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tllr.values = true := by
  decide +kernel
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10791899996900) c96tlll c96tllr (by decide +kernel) c96tlll_closed c96tllr_closed
theorem c96tlrl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlrl.values = true := by
  decide +kernel
theorem c96tlrr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlrr.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9004008833849) c96tlrl c96tlrr (by decide +kernel) c96tlrl_closed c96tlrr_closed
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 199169) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trll_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trll.values = true := by
  decide +kernel
theorem c96trlr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trlr.values = true := by
  decide +kernel
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 1414903471326) c96trll c96trlr (by decide +kernel) c96trll_closed c96trlr_closed
theorem c96trrl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trrl.values = true := by
  decide +kernel
theorem c96trrr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trrr.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 11641508865063) c96trrl c96trrr (by decide +kernel) c96trrl_closed c96trrr_closed
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 10791858113910) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5562569742) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 8906245577
noncomputable def c97tll : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0xa4cc336aa100006030a010014f2126296b08010a3207cd92ce62e05f004ac66e800000030a017cbe3cc96d40a4e3cc96d438be3cc96d46b080105688000000006000000a8c06000a2879e425826a0498669838d92ce62e0
noncomputable def c97tlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x6b0800944628af00003442001664b384e0014a8c140e0a280000c020014000140e0a287952c3226d48518b0926d482b8b095ed482b8b0938bd6336b0138fa7315ed97cfa7315ed97cbd6336b015ed48518b09
noncomputable def c97tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 717917085401) c97tll c97tlr
noncomputable def c97trl : GhostNGram.LocalTree 4 := unpackTree4 2 7 5 16 0x5f004a5753a38d92c771327cd92c7713238fa3cc6d2e5ed44ac84ce0a723cc6d2e7cfa3cc6d2e7cbd2ce80c67cfa64b7cbe38bd2ce80c60a7264b7cbe0a4c79e50866b1401078ae6b0800990b238fa64b7cbe26d449884ce
noncomputable def c97trr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 15 0x6ce04a59d1f26d52c799175ed52c7991780e80095897145848f3c578af00094a6b6b144a58ef3001448f2a2b84880002027852000020270000795181714180001203786800012030a280091e1b5098009303f
noncomputable def c97tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7358353799494) c97trl c97trr
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 2654366289018) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 7 0x12ce8f312c712b04a51e784981e54010123ca8c0024000), (unpackWindows 18 2 7 0x6b15ac25f01f3e38fa2bc7cd8e365ed49b57cbce2f26a029c0a4c28a0014000), c97t⟩
theorem c97tll_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tll.values = true := by
  decide +kernel
theorem c97tlr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tlr.values = true := by
  decide +kernel
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 717917085401) c97tll c97tlr (by decide +kernel) c97tll_closed c97tlr_closed
theorem c97trl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trl.values = true := by
  decide +kernel
theorem c97trr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97trr.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7358353799494) c97trl c97trr (by decide +kernel) c97trl_closed c97trr_closed
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 2654366289018) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 8906245597
noncomputable def c98tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cc0033cf0cc00f3033cc3cc3000cc3c030000c0c030330c0c330
noncomputable def c98tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f1033c400f10c3c4f0f10fcf0ff3c3ccf3f33c03cf3ff3c
noncomputable def c98tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c98tlll c98tllr
noncomputable def c98tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf0230308c302f0c08cf02f0008cc023f3c7fcf13000bcc02
noncomputable def c98tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e3f038300e3c03bf00ef0f08cfc23330bccc230f0bcfc2
noncomputable def c98tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c98tlrl c98tlrr
noncomputable def c98tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c98tll c98tlr
noncomputable def c98trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f33c03cf0033c30cf03330fc38ff0e0cc38f30efcc3bff0e
noncomputable def c98trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f33cfcf03f330fcfc3f3333cfccf3f03cc0cf3c33cc03f3
noncomputable def c98trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c98trll c98trlr
noncomputable def c98trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3030fc3c3ffff3c003f0c0ff3fcc3ff303fcf0ff333fccfff3
noncomputable def c98trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3c0fcfc3f3c3fcf3f33ffccf0333f0ccf0f33f03cf
noncomputable def c98trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196815) c98trrl c98trrr
noncomputable def c98tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259059) c98trl c98trr
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261134) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0xfcf0fc300), c98t⟩
theorem c98tlll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlll.values = true := by
  decide +kernel
theorem c98tllr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tllr.values = true := by
  decide +kernel
theorem c98tll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c98tlll c98tllr (by decide +kernel) c98tlll_closed c98tllr_closed
theorem c98tlrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrl.values = true := by
  decide +kernel
theorem c98tlrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlrr.values = true := by
  decide +kernel
theorem c98tlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c98tlrl c98tlrr (by decide +kernel) c98tlrl_closed c98tlrr_closed
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c98tll c98tlr (by decide +kernel) c98tll_closed c98tlr_closed
theorem c98trll_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trll.values = true := by
  decide +kernel
theorem c98trlr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trlr.values = true := by
  decide +kernel
theorem c98trl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c98trll c98trlr (by decide +kernel) c98trll_closed c98trlr_closed
theorem c98trrl_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrl.values = true := by
  decide +kernel
theorem c98trrr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trrr.values = true := by
  decide +kernel
theorem c98trr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196815) c98trrl c98trrr (by decide +kernel) c98trrl_closed c98trrr_closed
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 2) c98tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259059) c98trl c98trr (by decide +kernel) c98trl_closed c98trr_closed
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 2) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261134) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 15306245237
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43cccf30fcc03330cc00c000cc030ccc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ff03cf0f3c008c0e00cc3f3
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 1) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 15306245277
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e033b002003b00e03c70f100c0ccc3f30002
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff3f33fcc3ff03cf0f30f3b3ce00cc3f3
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 1) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 15306245337
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300e0f038c00233008cf020cf303fcc000c00c3003c3000f1
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff0ff333fcc3ff3333cf03f3c30cf0f33303cc33f3
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 15306245377
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a8c000120d9860000483c330000194800c0131652061800531780550000302000a00014380078131a4c000000006030cb8000a240000000ca040002634c3e
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18601319e3000119c678f0cc00098b3003098ce2cc1860009bc7000098cde5c055000989b000134a520c0004669483000138cd20c00281319ab
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38966403) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4e334c6719c4098c6699a5294a40048000), (unpackWindows 6 3 5 0x30cc0018061802a80028000), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38966403) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 15306245477
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cef0380cec03b0020038c0ec3c7ffc03c7cfc00c0cfc3ff0002
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffcff3ffcf3ff0fcc0f3c3cffce0f3b3ce00cf3f3
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 15306245497
noncomputable def c104t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0ff03ffc33f3fc0ccc0f33c3fcc0020c03833fc000c3f03c003c70033
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3300), c104t⟩
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  decide +kernel
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 15306245537
noncomputable def c105tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f39ceb300078131acc001f19ceb300002635cbc0000000060000046b918000013ae46000004e75cbc
noncomputable def c105tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x632c0002c98002c6b950e000b3ae543ad6b000030200015c8ca04055000030265ac0000c08002800050e
noncomputable def c105tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c105tlll c105tllr
noncomputable def c105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x632d39ced3ad6b4673b4e531939ced398cb4673b4eb5ac98ced394c64673b4e65ad19ced398cb2633b4eb5ac04c6d394c62633b4e632c04c6d394c60009b4665ac0026d1ad6b0009b4665ac04c6d3996b2633b4e
noncomputable def c105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3121099049766) c105tll c105tlr
noncomputable def c105trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a9919ce6cc00281319ab000b39ce6ad96b000989b000139cde5c055000989bb5ac002626ed630000483015539d5998aa300004832a9939cd95ad6b4e73b4e2a9804c5958aa64673656015498d59980002633797
noncomputable def c105trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb5ad39ce76d8cb4e739db65ad39ce76ed6b46739db632d19ce76d96b46739db531939ce76ed6b26339db632c98ce76d96b26339dbb5ac04c676caa64e739b3632c04c676d96b01319db531898ce76d4c646739db
noncomputable def c105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22899276211) c105trl c105trr
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1746791775054) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x275cc6b99cea98d6739c6734c6604c40048000), (unpackWindows 8 3 5 0xb5accb598cb298c2a9802a80028000), c105t⟩
theorem c105tlll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlll.values = true := by
  decide +kernel
theorem c105tllr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tllr.values = true := by
  decide +kernel
theorem c105tll_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c105tlll c105tllr (by decide +kernel) c105tlll_closed c105tllr_closed
theorem c105tlr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tlr.values = true := by
  decide +kernel
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3121099049766) c105tll c105tlr (by decide +kernel) c105tll_closed c105tlr_closed
theorem c105trl_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trl.values = true := by
  decide +kernel
theorem c105trr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105trr.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 2) c105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22899276211) c105trl c105trr (by decide +kernel) c105trl_closed c105trr_closed
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 2) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1746791775054) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 15306245577
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33b0020038c0e03c70f100c0cfc3ff0002
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffcfccff30fff0f3cf3803303cc3f3
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 21706245217
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x554631a36015497c68d80553e31a3694a40002498002be2d50e000b18b543a929000092694a40000c0800045a328101540000c08000462d180000000006000003e2d1800000000ca04002800050e
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5524f8c6518aaa3e3194694a4f8c651954925f19462aa897c651a9293e3194694a497c6519549012f9462aa804be51a529012f946a4a400264f9549000993ea4a404be51a92925f1946
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553626532158) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x94a404be32e929012f8cb000a04be2ae529000979ba4a40025e6c002c6318ab000118c5a5e5230000483000097c5a5caaa4631946a4a518c651954946319462a8c000120c055000979b
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154f8c634c05546318d3552518c632e52946318cba4a518c632caaa46318cb5524f8c632e5293e318cba4a4f8c632d54925f18cb94a497c632e92925f18cb2aa897c632caaa3e318cb
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1462706043083) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553700096326) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8c62f8c52f8812f8c5af8b40048000), (unpackWindows 7 3 5 0x5551549525294a402a80028000), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553626532158) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1462706043083) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553700096326) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 22986245217
noncomputable def c108tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x94a400264fa929000993e000af8c68da9290000926000a97c68d8002c631a36000a0001438055000030294a40000c080003e2d281000000006000000003281000118b4a065290000926
noncomputable def c108tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5a3e3194694a518c651a9293e31946016897c651a5293e319462d24f8c651a52925f1946a4a497c6518b49012f94694a404be51a929012f946016804be518b4925f1946
noncomputable def c108tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 775510071614) c108tll c108tlr
noncomputable def c108trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2929012f8cb2d2404be32c002812f8ab94a40025e6e929000979b94a404be32c00025f1697000118c5a5caa300004832d2518c651805a4631946948c000120c055000979b
noncomputable def c108trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2be318d3000b18c634cb4946318cb94a518c632e92946318cb016918c632e9293e318cb2d24f8c632c05a25f18cba4a497c632cb4925f18cb94a4f8c632c05a3e318cb
noncomputable def c108tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553666279627) c108trl c108trr
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2828578003270) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2318be314be204bc0048000), (unpackWindows 7 3 5 0x2d0b49525294a402a80028000), c108t⟩
theorem c108tll_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tll.values = true := by
  decide +kernel
theorem c108tlr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tlr.values = true := by
  decide +kernel
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 775510071614) c108tll c108tlr (by decide +kernel) c108tll_closed c108tlr_closed
theorem c108trl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trl.values = true := by
  decide +kernel
theorem c108trr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108trr.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553666279627) c108trl c108trr (by decide +kernel) c108trl_closed c108trr_closed
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2828578003270) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 586573297
noncomputable def c109t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00230380f100c0c3000300cd
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c109t⟩
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  decide +kernel
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 1034573297
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f133c40f1c3c7cf100300f0c3c0c3000c3030f0c300c
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce00cfc0ec038c0e333bccd000b0cdffc40cd3337002
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 1162573297
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc080f103370023cc000c00c0c300cc030c
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303ccc0ec3083c2cf08f0e
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 1226573297
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc0e00cc0f303c40cd00c0c300033002
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 138573397
noncomputable def c113t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f100c0c3000300cd
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c113t⟩
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  decide +kernel
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 394573397
noncomputable def c114t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00230380f100c0c3000300cd
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c114t⟩
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  decide +kernel
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 458573397
noncomputable def c115t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0023008c0e00c40f100c0c3000300cd
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c115t⟩
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  decide +kernel
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 522573397
noncomputable def c116t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3000b00230380f100c0c3000300cd
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c116t⟩
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 1) c116t.values = true := by
  decide +kernel
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 586573397
noncomputable def c117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00230380f100c0c3000300cd
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c117t⟩
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  decide +kernel
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 842573397
noncomputable def c118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c008c0230380f100c0c3000300cd
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c118t⟩
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  decide +kernel
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1034573397
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0000c30cc0f330003c0cc300f0c03030000c0c0303c0c0fc30
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf337000200fc400cd0c33400f10c3c4c30c03030cc0c003303cf1
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49164) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3308c00ec030bc0c2c330b030230c08cc02f000b0c02f300bc302
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0cc03330f33800330c0ccc30e3cc383c0e3c038cc0e3f03830ce
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0x3c3300), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49164) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 1162573397
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333038f0e030b002cc0b0c203c400c0c3033000c0c303cc00cd
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1226573397
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc0e00cc0f303c40cd00c0c300033002
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 394573597
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380c3c30b002cc08c0e03c403c0cf033000c0c303cc00cd
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 458573597
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33038f0ec30b002cc08cc203c433c0cc4f3000c0c3000f00cd
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 522573597
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c380c3c308302cc08c0e033433c03c4f3000c0c3000f3002
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 586573597
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3000c303303b302c308f0e033433c03c4f3000c0c3000f3002
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1034573597
noncomputable def c126tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab114c6ac2eab8012aa8c32e004aaa30cbc931aa82aaf24c6aa2eabc931aa82aae004aaa30cbc531aa82aaf14c6aa2eabc531aa8000a001aaa00000000180000064c46000004531180000b14c6aa0002c931aa8
noncomputable def c126tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea745314d4001d14c5350aa745314d4ba9c64c535000719314d42a9c64c53530c719314d4c330004aac0aac0012ab0bab0004aac2eac4931ab0c33114c6ac0aac4931ab0c33124c6ac000700064d4
noncomputable def c126tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207339383472) c126tlll c126tllr
noncomputable def c126tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1586263575d55d498d5d75975263575d000098d5c54000262328100000355c54055263575dc31c0049350aa700124d4ba9c0049352ea749314d4001d24c5350aa749314d4c31d24c53500000003281
noncomputable def c126tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19860255be165d40956f855860255be101540956f855862635be1661898d6f855750255be155d498d6f85986025575d015498d6f85975025575d01540955d75575025575d56180955d759752635be1
noncomputable def c126tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1753997334365) c126tlrl c126tlrr
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3352026092756) c126tll c126tlr
noncomputable def c126trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab124c589aeac4531626c33114c589b0cc19316262ab064c589aeac19316262ab114c589aeac000662666180002468aac0006626000b24c5438002800050e000a64c5438002c53150e5618000246b0cc0006626
noncomputable def c126trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550249c46561898a71199862629c4655d498a711998600c9c46015498a71199752629c4665d4032711805500c9c4655d4032711aeac0012626c33124c5898aac0012626c330004989958600c9c46
noncomputable def c126trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207343576614) c126trll c126trlr
noncomputable def c126trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2eabc931556c32f14c5558aabc9315562aaf14c555aeab9931556c32e64c555aeabc53155666180002529975000094a561800025299860249c4665d409271195860249c4655d40002528aab9931556
noncomputable def c126trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x198602498bb65d409262ed58602498bb015409262ed58626298bb661898a62ed57502498bb55d498a62ec00026298bb015498a62ef0cb80125562aae004955aeab8012556000003262ed97526298bb
noncomputable def c126trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3353238246742) c126trrl c126trrr
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474518359110) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x12926314c4c9882494c5203240030000), (unpackWindows 13 3 5 0x6198bab055630cbdd572aaecc3158632ea55d402a80028000), c126t⟩
theorem c126tlll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlll.values = true := by
  decide +kernel
theorem c126tllr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tllr.values = true := by
  decide +kernel
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207339383472) c126tlll c126tllr (by decide +kernel) c126tlll_closed c126tllr_closed
theorem c126tlrl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlrl.values = true := by
  decide +kernel
theorem c126tlrr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlrr.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1753997334365) c126tlrl c126tlrr (by decide +kernel) c126tlrl_closed c126tlrr_closed
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3352026092756) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trll.values = true := by
  decide +kernel
theorem c126trlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trlr.values = true := by
  decide +kernel
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207343576614) c126trll c126trlr (by decide +kernel) c126trll_closed c126trlr_closed
theorem c126trrl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trrl.values = true := by
  decide +kernel
theorem c126trrr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trrr.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3353238246742) c126trrl c126trrr (by decide +kernel) c126trrl_closed c126trrr_closed
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474518359110) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1162573597
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccc0e3c383c2cc0b0c2cf080cd0cf00f13cc003030c033000f3002
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1226573597
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c008c0e03cc0f100c0c3000f00cd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 586581297
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1226581297
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccc0ec008c0200cc0f1003400c00c0c3000c40cd
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 74581397
noncomputable def c131t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c131t⟩
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  decide +kernel
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 138581397
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 202581397
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038003000b00230080f1003400c00c0c3000c40cd
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 266581397
noncomputable def c134t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c134t⟩
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  decide +kernel
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 394581397
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 458581397
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 522581397
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038003000b00230080f1003400c00c0c3000c40cd
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 586581397
noncomputable def c138t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e000c0cdc008c0200c40f100c0c30003000d
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c138t⟩
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  decide +kernel
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 714581397
noncomputable def c139t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cc0cdc008c0200c40f100c0c30003000d
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c139t⟩
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 1) c139t.values = true := by
  decide +kernel
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 842581397
noncomputable def c140t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cc0cdc008c0200c40f100c0c30003000d
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c140t⟩
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  decide +kernel
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 906581397
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0340f1c3c400d003300c00c0c30f0c0031
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc33c008c02c334ccdf334c0e
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 1) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1034581397
noncomputable def c142tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f030fc0c03030000c0c030f00c33030
noncomputable def c142tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0033f0f00003330f0303c3c0f00c3c0f0f0
noncomputable def c142tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196848) c142tlll c142tllr
noncomputable def c142tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4f0f1fc3c430f1c00c400f1c03c730f1
noncomputable def c142tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0037f3f10003733f130fc7c3f10cfc4f3f1
noncomputable def c142tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c142tlrl c142tlrr
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c142tll c142tlr
noncomputable def c142trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33430cdcc334c0cdf003400cdc0337c0cd
noncomputable def c142trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3733cd3cf37c3cd00f3703cd30f3433cd
noncomputable def c142trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c142trll c142trlr
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00cf0033300cff0cecc338f0ce000cff00e0c038f00e30038c002f00083002f003830ce
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c142t⟩
theorem c142tlll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlll.values = true := by
  decide +kernel
theorem c142tllr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tllr.values = true := by
  decide +kernel
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196848) c142tlll c142tllr (by decide +kernel) c142tlll_closed c142tllr_closed
theorem c142tlrl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlrl.values = true := by
  decide +kernel
theorem c142tlrr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlrr.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c142tlrl c142tlrr (by decide +kernel) c142tlrl_closed c142tlrr_closed
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trll.values = true := by
  decide +kernel
theorem c142trlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trlr.values = true := by
  decide +kernel
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c142trll c142trlr (by decide +kernel) c142trll_closed c142trlr_closed
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1098581397
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e00cc0cdc008c0200c40f100c0c30003000d
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1162581397
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd0c340310cc40f13cc000c00c0c300cc030c
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccc23038f0e3c080c2c008c02cc0b0c2
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 1) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 1) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1226581397
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccc0ec008c0200cc0f1003400c00c0c3000c40cd
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 74581597
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e030c0cdc008c0200c40f100c0c3000f000d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 138581597
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e030c0cdc008c0200c40f100c0c3000f000d
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 202581597
noncomputable def c148t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e030cc02000b00200380f1003403c00c0c3000c40cd
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c148t⟩
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 1) c148t.values = true := by
  decide +kernel
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 394581597
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc40f13cc003c00c0c300cc033c
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc23038f0ecc08f020337002300b0c2
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 1) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 458581597
noncomputable def c150tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400d00f033c00c0c303cc0031
noncomputable def c150tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33308c0e3c38f02c008c02cc0b0c2
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c150t⟩
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tl.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 1) c150tr.values = true := by
  decide +kernel
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 522581597
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3433103c400d00f033c00c0c303cc0031
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ccc23038f0ecc08f02c008c020c0b0c2
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 586581597
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d033433103c400d00f033c00c0c303cc0031
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0e000c303c308cc2300b3023c08c0e
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 778581597
noncomputable def c153tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034c0d03c70f1003703c00c7c3000c0c3000f3031
noncomputable def c153tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0e03cf0f3f33700203370cd3334c02
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tl.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 1) c153tr.values = true := by
  decide +kernel
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 842581597
noncomputable def c154t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e03cc0cdc008c0200c40f100c0c3000f000d
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c154t⟩
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  decide +kernel
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1034581597
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x31000f3003c3cfc033f0ccfc3f3f030fc003f0c0fc03030000c30030cc0c3c3f0
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc003400cdfffc73ff13ffc4000df3fc70ff133fc7c0f1c03c4c0f103fc43ff1
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x23ff37ffcd0ff34cfcdf3f373fcd03f34c3cdf0f3403cd30337c0cdc0f370fcd
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccf3cefcf3b00f30cf38c0cef0338300e0c00b000ecc03b33ce
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1098581597
noncomputable def c156tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1c0f003103c7c3000c303030c003c
noncomputable def c156tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33400dc034ff1f3c43f1cfc7ff1
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c156tll c156tlr
noncomputable def c156trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02ff34002c00b3cd3337ccd0f34fcd
noncomputable def c156trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cfcce303bc0e33380f3
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c156t⟩
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tll.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tlr.values = true := by
  decide +kernel
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trl.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156trr.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1162581597
noncomputable def c157tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc00f30c3cc0cf300c0c33030000c30030300c0f030
noncomputable def c157tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c40031c00c400f103cf30f3c3fcc0003cc00f0cf3c
noncomputable def c157tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c157tlll c157tllr
noncomputable def c157tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x373cf100fc703f1c33c4ccf10c3c730f1033c43cf1
noncomputable def c157tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cdc0334c0cd0c334cf0d300340f0dc3c3400cd
noncomputable def c157tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c157tlrl c157tlrr
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c157tll c157tlr
noncomputable def c157trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf08c002f00083002cf3340002c3334cccd0f3370002
noncomputable def c157trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c38300ecc038f00eccf08000e30f0bc3c20cf08c00e
noncomputable def c157trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c157trll c157trlr
noncomputable def c157trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf380ccec33383cce0033b00ce0fc3b3f0e3fc3830ce
noncomputable def c157trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3c33ccccf30f3ccc0f330f3800f3c03cc0cf3
noncomputable def c157trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c157trrl c157trrr
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53006) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c157t⟩
theorem c157tlll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlll.values = true := by
  decide +kernel
theorem c157tllr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tllr.values = true := by
  decide +kernel
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c157tlll c157tllr (by decide +kernel) c157tlll_closed c157tllr_closed
theorem c157tlrl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlrl.values = true := by
  decide +kernel
theorem c157tlrr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlrr.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c157tlrl c157tlrr (by decide +kernel) c157tlrl_closed c157tlrr_closed
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trll.values = true := by
  decide +kernel
theorem c157trlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trlr.values = true := by
  decide +kernel
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c157trll c157trlr (by decide +kernel) c157trll_closed c157trlr_closed
theorem c157trrl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trrl.values = true := by
  decide +kernel
theorem c157trrr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trrr.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c157trrl c157trrr (by decide +kernel) c157trrl_closed c157trrr_closed
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53006) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1226581597
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3c008c0230380f1003403c00c0c3000c40cd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 2570597357
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0023008c0e00c40f100c0c3000300cd
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 2570597537
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc00f0c0f0003c300f0f03c330303c0c3c030000c0c0300c0c3f030
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f1ccfc4c3f100fc703f1f0fc730f13c3c700f1c00c400f10c3c7f0f1
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0020c00b00023c337f0cd3000bc0cd0c33700cdfcfc400cd3033730cd
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003fc00ffc338000fc003c30cecc338f00ef0038300efc038f0ce
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 2570597577
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340310cc40f13cc003c00c0c300cc033c
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cc0e3c3800f030b0c2300b3023c08cc2
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 1) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 5642597217
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc008c0e000c0cd00c0c3003c4002
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 6282597217
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b002cc080c23cc00f100c0c300cc00cd
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03cc3f3003c033cf08c0e3c38333
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 1) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 8970597357
noncomputable def c164t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0023008c0e00c40f100c0c3000300cd
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c164t⟩
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  decide +kernel
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 10250597217
noncomputable def c165t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f00230380cd00c0c3003c4002
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c165t⟩
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  decide +kernel
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 11914597217
noncomputable def c166t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e000c0cd00c0c3003c7002
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c166t⟩
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 1) c166t.values = true := by
  decide +kernel
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 12042597217
noncomputable def c167t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc008c0e000c0cd00c0c3003c4002
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c167t⟩
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 1) c167t.values = true := by
  decide +kernel
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 12682597217
noncomputable def c168t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00cc00f30380c2c308f0ec0080f1033433000c0c303cc3302
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c168t⟩
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 1) c168t.values = true := by
  decide +kernel
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 15370597397
noncomputable def c169t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff002f008c0e30c40f100c0c3030300cd
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c169t⟩
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 1) c169t.values = true := by
  decide +kernel
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
