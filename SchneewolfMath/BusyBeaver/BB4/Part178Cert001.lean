import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c69M : Machine 4 := unpackMachine4 174613277
noncomputable def c69tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x5482b8c8e000001635c632380a344102aa0c8e00000182bb01c141038e800640a8a130d1040aa8323800000465658705028d10001901c144c3440006407050e8a0e0000006000000000000018004050e0000006001038e8000005030000012a2b01c14
noncomputable def c69tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x69e7a0c82090fc0039ee7a92a845000e47333d482d800391b8cb19b2b06934a0c8207ed000152e7a92a2ba00051ae32c6567886986b8cb1959e21a61a81fb03c4c7b21680000cd9000051a81fb03c4cb77a180000d31b2dde87195966698
noncomputable def c69tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 106128880184) c69tlll c69tllr
noncomputable def c69tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x46dad9667333de1ed0d39e7d3db8800152d3c582bdc1ed0d3333cfa76000152cfb182bdc00054bb7160af700039ed3c5828571ed0dece6679f500039ecfb182857000e7b4f6e2d7400039ee79f635d0000e7b3e9e2d7400039eeddb8b5d0000e7bb7160a15c
noncomputable def c69tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x21a61a55419262100002e58cacb0d471d1400003201d000006b8c6428046880a00003201d00146955064988530d10000000a010000000000c28051b6b60cdb8bd947b434d3dbb76e21ed0d3b76eddb880a344000000280400001057190a01
noncomputable def c69tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 138781680137526152) c69tlrl c69tlrr
noncomputable def c69tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 29809550386842400) c69tll c69tlr
noncomputable def c69trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x753c5ae33d40001db716b8cf54c34f1b719633d4f3d900019b70b50a34f1b719633d40001d3ec6b8cf500002d8c15d825530d264103f609500002d4951582540001d9ea415c8d2695a00064101546881c0c81550750a3499040fd82540000b8b0576095
noncomputable def c69trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x6880a000000e021c74500000038082a5b9b76e2c1ad0a96e4fa78b06b42a5b94f6e2c1ad1cf684ccf3ec6f473da14f6edc5a51cf686ddbb7169473da19e7d3c5a56d6ef2b2cce64347236cce667a96d1cf684fa7b716942a5b99e7d8c1ad
noncomputable def c69trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 11917963885319429) c69trll c69trlr
noncomputable def c69trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 14 0x758c15deb080001d8b0577ac24c34f1040fdeb08f3d90001905a820a34f1040fdeb080001d525457ac200002d8d719299930d2640aa84a6600002d482b929980001d9632b465abd0d300000068386881c000033a420a349902aa129980000b8b5c64a66
noncomputable def c69trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 13 0x54b4f16bb91b00152edc5aee46c0054b9ea4174bb86986800000400c6934a0c81568a300152cfb1aee46c73da14f6e2d3821cf686ddb8b4e0873da19e7d8d3821c8db1b7196dc6873da1333d4df2a1cf684fa78b4e080051a000001003
noncomputable def c69trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 123210998157641442) c69trrl c69trrr
noncomputable def c69tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 687194774030) c69trl c69trr
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 212853190669577269) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 40 3 7 0xdbb76d3dbb67d3dbb716ba78b5cfb1ad9ccce6dc65dbb7153db8a7d3c5b7160a78b04fb1833cfb18b057b182bcccf533cfa7333cf2cce667a92b16b8d635c6719635495173d4824103f066dc2b2ccea415d9632b2055403208000337195960640a8006400000600000), (unpackWindows 27 3 7 0x36b7791b6b639ed03cf645bbd0c69e7a0073d1c8db5e86986934a002a500391a61a7828d3c2071d4c349851a4c6881c0000e86986800a3471d14986880a3440d10140000a00000), c69t⟩
theorem c69tlll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlll.values = true := by
  decide +kernel
theorem c69tllr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tllr.values = true := by
  decide +kernel
theorem c69tll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 106128880184) c69tlll c69tllr (by decide +kernel) c69tlll_closed c69tllr_closed
theorem c69tlrl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlrl.values = true := by
  decide +kernel
theorem c69tlrr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlrr.values = true := by
  decide +kernel
theorem c69tlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 138781680137526152) c69tlrl c69tlrr (by decide +kernel) c69tlrl_closed c69tlrr_closed
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 29809550386842400) c69tll c69tlr (by decide +kernel) c69tll_closed c69tlr_closed
theorem c69trll_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trll.values = true := by
  decide +kernel
theorem c69trlr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trlr.values = true := by
  decide +kernel
theorem c69trl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 11917963885319429) c69trll c69trlr (by decide +kernel) c69trll_closed c69trlr_closed
theorem c69trrl_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trrl.values = true := by
  decide +kernel
theorem c69trrr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trrr.values = true := by
  decide +kernel
theorem c69trr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 123210998157641442) c69trrl c69trrr (by decide +kernel) c69trrl_closed c69trrr_closed
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 2) c69tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 687194774030) c69trl c69trr (by decide +kernel) c69trl_closed c69trr_closed
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 2) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 212853190669577269) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 174613297
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7f0cc0c40f10c3330c00c3030f0c0f0c
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30fc3ef00c0c3f334c32f3c400d3334c3e
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 174613337
noncomputable def c71tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55de8ebb00000ebd1c500558e4eba06456393ae80ab4007271400000000601053800018000017a386022b40072714
noncomputable def c71tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb275e8b400051c32815a0a000e4762b400002812ad8ebd1d122b63af47442ad00000a040000003281
noncomputable def c71tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1723857431472) c71tll c71tlr
noncomputable def c71trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2800058e2ad9475e3462b651d78d15a0a0000e08ab649d78d1000b475e8b56c8d1d7a2d8ad8000e3262b649d78d1
noncomputable def c71trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6456ebd18ed915807263b0156ebd18ec0558000403000b7a396396c88e4e5de5b237a397799158000403
noncomputable def c71tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1565649798542) c71trl c71trr
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1565727226413) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xa3af275dd7a0072bd1c39380018000), (unpackWindows 10 3 5 0x16c8c56c2ad8c8ac055c5682ad0b4140028000), c71t⟩
theorem c71tll_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tll.values = true := by
  decide +kernel
theorem c71tlr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tlr.values = true := by
  decide +kernel
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1723857431472) c71tll c71tlr (by decide +kernel) c71tll_closed c71tlr_closed
theorem c71trl_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trl.values = true := by
  decide +kernel
theorem c71trr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71trr.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 2) c71tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1565649798542) c71trl c71trr (by decide +kernel) c71trl_closed c71trr_closed
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 2) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1565727226413) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 174613357
noncomputable def c72tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15a01c632000049d47145dda000e3200003a327140000000060105380001802ad001c9c500004632714
noncomputable def c72tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11938a04ab400002810000000ca04056c64e8d0015a38c6320056ba318c8015b18c63200558e3275c
noncomputable def c72tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23297071304) c72tll c72tlr
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x156000100c002c6326ba000b2751ae80028e326ba000a0001638abb80726ba000ae8c9ae8002c631935000a38c64d4002ba319352aee01c64d5682800391d0156393ae84002c64ea2d000b27464d56828000382
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61399681) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x49d48c64e8c871900728c62e8c4718c9d100e319380018000), (unpackWindows 6 3 5 0xabb80ab2ad0b4140028000), c72t⟩
theorem c72tll_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tll.values = true := by
  decide +kernel
theorem c72tlr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tlr.values = true := by
  decide +kernel
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23297071304) c72tll c72tlr (by decide +kernel) c72tll_closed c72tlr_closed
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61399681) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 174613377
noncomputable def c73tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x158ca85e3d20000568f69c3414d8c00da3d2000072a178f4800001e3da0c005348003692140000000000c0081470000030000001a3da0c0000002a179214
noncomputable def c73tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x41734f68a8580014d0da2a16041734368a8580014d3da2a16041734a28a858105cd68a2a16001540a85e497105cd0002a16041734028a858105cd78a2a160
noncomputable def c73tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2029427796) c73tlll c73tllr
noncomputable def c73tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x2178f6875735800000a0d348140003687400003da3da1d14d200000140400000000c50141736178a8580000768f68f700001de3da3dc000003da0c501
noncomputable def c73tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x14d61e3da28f5735800368a3d14d61a3da28f5735868f68a3d00015e2a178d5541778a85e355505ca2a178d4000568a85e355505da2a178d4535800368a3d
noncomputable def c73tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 373932748725813) c73tlrl c73tlrr
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1432470331744) c73tll c73tlr
noncomputable def c73trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5cd61e28a2a15735800a28a855cd60a28a2a15735868a28a8501540f68f5da4055085e3d76914d60a85e28f573582a178a3d01540368f5da5735800028a85
noncomputable def c73trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x15e3da343800003da707020001400003438000568f68d0e00056178f6a34d205000007025cd60f68a2a15735885e28a8500534368f6a34000085e48702
noncomputable def c73trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408296999783045) c73trll c73trlr
noncomputable def c73trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x41734368f61ac014d0000080341734000361ac014d0da3d86b5505de3da34f954172a178d3e0053436928c89541700368d3e5505da3da34f8001585e4a342
noncomputable def c73trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x105cd78a8587b4173402a161ed05cd28a8587b41735a2a161ec001568f6907341734f68f61ac014d85e3d86b41736178f61ac001578f69073
noncomputable def c73trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1431258257515) c73trrl c73trrr
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1034360086) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 408298800450109) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x1e2a168a84a2a100a84a85e78f69a3da0036a178f3da3c368f85e28f68a0da29e28a68a28a28a00a28000a0000c0000), (unpackWindows 9 3 6 0x1541700054055041734014d14d20d205000140000), c73t⟩
theorem c73tlll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlll.values = true := by
  decide +kernel
theorem c73tllr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tllr.values = true := by
  decide +kernel
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2029427796) c73tlll c73tllr (by decide +kernel) c73tlll_closed c73tllr_closed
theorem c73tlrl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlrl.values = true := by
  decide +kernel
theorem c73tlrr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlrr.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 373932748725813) c73tlrl c73tlrr (by decide +kernel) c73tlrl_closed c73tlrr_closed
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1432470331744) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trll.values = true := by
  decide +kernel
theorem c73trlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trlr.values = true := by
  decide +kernel
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408296999783045) c73trll c73trlr (by decide +kernel) c73trll_closed c73trlr_closed
theorem c73trrl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trrl.values = true := by
  decide +kernel
theorem c73trrr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trrr.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1431258257515) c73trrl c73trrr (by decide +kernel) c73trrl_closed c73trrr_closed
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1034360086) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 408298800450109) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 174613437
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56ab6add00000ede22500568e6eda0015a01ab740ad400768940000000060105380001800001b9b86000002b78894
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a0a000ec7400000032810001370ca04008cddb9e06a22000e7600088d5b9e00023b56e780ad40000281
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23281970640) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b69b56d534ada000354d2b68356d5340002b73745000bb56f0d4002cddbc352b5001cdd140003b73745
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15aedce8ec0568073a3b015aadce8ec002ee6e68e6a0a0000e08002800068e000a39b9a380568000403
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745795335501) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685095989) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4ddbdab6356ddb9ab7300e7b9b87373b6a56d401a80018000), (unpackWindows 5 3 5 0xad2b50d4140028000), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23281970640) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745795335501) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685095989) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 174613457
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3cc0c733c00c3c300cf0f3c
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0fbccd33c7cf13334c32
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 174613477
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cc0c433c00c3c30f0f333c
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcf230fbc323337ccd30c8cf2
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 174613497
noncomputable def c77tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c303f0c3fc303c0c3f030000c03030cc0c03c30
noncomputable def c77tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33c3c0f0fc3c00cf0f0f0cccc0f330fccc0fcf0
noncomputable def c77tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13104) c77tlll c77tllr
noncomputable def c77tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c7cc31f0cc400f103cf3cf3ccccf0f33cfccf3c031
noncomputable def c77tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd30c37c30d00334cc0df33c4c00df0037cc0d
noncomputable def c77tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c77tlrl c77tlrr
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c77tll c77tlr
noncomputable def c77trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f337cccd0f3373ccdfc3340ccd0c33730cd3c334cccd
noncomputable def c77trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303ecc3cb3cf20c0fb3c320cf3733cdcc0cb3332
noncomputable def c77trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c77trll c77trlr
noncomputable def c77trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3033f00ffc033cc0cf003cf0f8333ecccfbf003
noncomputable def c77trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c33f30ffcc30cf0c3cc3cc30cf0c3fc30f3cc3
noncomputable def c77trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c77trrl c77trrr
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 6 3 2 0xfcfcc3f00), c77t⟩
theorem c77tlll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlll.values = true := by
  decide +kernel
theorem c77tllr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tllr.values = true := by
  decide +kernel
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13104) c77tlll c77tllr (by decide +kernel) c77tlll_closed c77tllr_closed
theorem c77tlrl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlrl.values = true := by
  decide +kernel
theorem c77tlrr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlrr.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c77tlrl c77tlrr (by decide +kernel) c77tlrl_closed c77tlrr_closed
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trll.values = true := by
  decide +kernel
theorem c77trlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trlr.values = true := by
  decide +kernel
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c77trll c77trlr (by decide +kernel) c77trll_closed c77trlr_closed
theorem c77trrl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trrl.values = true := by
  decide +kernel
theorem c77trrr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trrr.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c77trrl c77trrr (by decide +kernel) c77trrl_closed c77trrr_closed
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 174613557
noncomputable def c78tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x58b94add00163872b741bd8800add00162052b740058a94add0000189e26500002b789940000000060105380001802b5001da6500003b78994
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xade815bc45000aa56f115a828003b1d015a3b4fa84002ef13c3500013c4ca040006f13281015aade27d0ad400002810000000ca07b1a000050d
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23872990672) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1a828000382000a0001a38b1a394a56d2c6987295b4b1a6f0e56d2c6800295b4b1a014a56d000b876f114b1a2b7874d2c68ede1d34b1a294a56d
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x163876e98c058815ba630162a56e98c058b95ba63015a000100dbd88003a5b000b89e2338002ab788ce000aede2338058ef13a63
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 746922141902) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731233349) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x61db72b6a56c0adbb7856f189e003b6f13de1d8729ca5294a029400280018000), (unpackWindows 8 3 5 0x2b7adec405880ad2b50d4140028000), c78t⟩
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tll.values = true := by
  decide +kernel
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23872990672) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 746922141902) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731233349) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 174613597
noncomputable def c79tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x25158e8cce801579b333a0ab933367c48ae4ccd9f100558e8cce88ad001d1e5000033367940000000060105380001802ad001d1e5000066ccca0
noncomputable def c79tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xabd007463d8af401d18f5728d199b2d000b6666cb5728d999b2d00016664a056828003a1d2ad00000a062b400002810000000ca04002d199b2d
noncomputable def c79tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2548499795176) c79tll c79tlr
noncomputable def c79trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1728800058e5ca23a3179a2b959998d95a0a0000e08002800058e2ae546663662b951998d92af4ccd98f62bd333663d8ae4000e344ab959998d9
noncomputable def c79trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55e6cfd4b94579b3f52e51580749330156ccda4ce515b33693300019b3d00c0558e8fd235ca39b3179805580004039456000100e5158e8fd23
noncomputable def c79tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778880486) c79trl c79trr
noncomputable def c79t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1127441981) c79tl c79tr
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb333466599b0074cd983a300018000), (unpackWindows 10 3 5 0x22b915725ca328ac055c5682ad0b4140028000), c79t⟩
theorem c79tll_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tll.values = true := by
  decide +kernel
theorem c79tlr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tlr.values = true := by
  decide +kernel
theorem c79tl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2548499795176) c79tll c79tlr (by decide +kernel) c79tll_closed c79tlr_closed
theorem c79trl_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trl.values = true := by
  decide +kernel
theorem c79trr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79trr.values = true := by
  decide +kernel
theorem c79tr_closed : every (GhostNGram.checkLocal c79M c79S 2) c79tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778880486) c79trl c79trr (by decide +kernel) c79trl_closed c79trr_closed
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 2) c79t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1127441981) c79tl c79tr (by decide +kernel) c79tl_closed c79tr_closed
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 174621217
noncomputable def c80tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x162f7bdf200588def7c80162c7bdf20058806f7c80000000060105380001805de2000df20058c98f7c8
noncomputable def c80tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1265185400031f26150000f7c9854000328c2812ad00000a0400000032810000f930a04ab40072615
noncomputable def c80tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23821862864) c80tll c80tlr
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x156000100c002bdf28b2000b26522c80028df28b2000a0001638abb80728b2000ac7ca2c80558df265d000ac7be514002bdef945000b263e5140558e4cba1000af9328b4abb806f945000a37be5156828000382
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1546859329821) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x49947be4c7c86f900727bdec7bc6f7c98f00def9300018000), (unpackWindows 6 3 5 0xabb80ab2ad0b4140028000), c80t⟩
theorem c80tll_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tll.values = true := by
  decide +kernel
theorem c80tlr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tlr.values = true := by
  decide +kernel
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23821862864) c80tll c80tlr (by decide +kernel) c80tll_closed c80tlr_closed
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1546859329821) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 174629217
noncomputable def c81tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034ccdf3340f100c3c30c0c70f1
noncomputable def c81tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf3e30f833eccfbf3e
noncomputable def c81t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c81tl c81tr
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c81t⟩
theorem c81tl_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tl.values = true := by
  decide +kernel
theorem c81tr_closed : every (GhostNGram.checkLocal c81M c81S 1) c81tr.values = true := by
  decide +kernel
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c81tl c81tr (by decide +kernel) c81tl_closed c81tr_closed
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 1454637217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc7cf1c3c4cf10fc70f0c0c7c3000c303003c00f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30ff00fc0fcc3fc3e33f8c323337ccd30fbcfe
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 1) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 1) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 2734637217
noncomputable def c83t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc3ef00f30ff3370f1333703100c3c3003c4c32
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  decide +kernel
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 5294637217
noncomputable def c84tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c800d3337ccdc0c40f100c3c3000c70f1
noncomputable def c84tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c0c3000f003f00f0c3
noncomputable def c84t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c84tl c84tr
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c84t⟩
theorem c84tl_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tl.values = true := by
  decide +kernel
theorem c84tr_closed : every (GhostNGram.checkLocal c84M c84S 1) c84tr.values = true := by
  decide +kernel
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c84tl c84tr (by decide +kernel) c84tl_closed c84tr_closed
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 7854637217
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eb4000028101575932b62cf5d64cad82ad00000a040558e0caa000000000601053800018000015930602cf58e0caa0
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aed0655f25767c99592d7aec000df05767c19592d0001260ca05682800381d000b06564b4002c99592d
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c85tll c85tlr
noncomputable def c85trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x558000403000b59316397678e0c5d65d9f5931758002800058e2aed2655f25ebb49957c95a0a0000e09767800058e
noncomputable def c85trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7aeccac98fecf5b2b2b332aeccac98fecf58070b332ad001c185deb400706170000cac985c055b2b2b33
noncomputable def c85tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089557881859) c85trl c85trr
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111850502089) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x932b06559590070ac9838300018000), (unpackWindows 10 3 5 0x1ebb15765d9f67ac055bd682ad0b4140028000), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85trl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trl.values = true := by
  decide +kernel
theorem c85trr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85trr.values = true := by
  decide +kernel
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089557881859) c85trl c85trr (by decide +kernel) c85trl_closed c85trr_closed
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111850502089) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 9134637217
noncomputable def c86tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16ef7bdf0005b8def7c0016ec7bdf0005b806f7c00000000060105380001805d6e000df0005bc18f7c0
noncomputable def c86tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aea01be1740558e0caa1000af8324b4000324c2812ad00000a0400000032810000f830a05682800381d
noncomputable def c86tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24626907080) c86tll c86tlr
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15637c195c0003df06170001064985cab40070617000b064aec805580004030000c7c185c002b1f0bb22aea01c2ec80028df0bb25a0a0000e080028def85d000ac7be174002bdef85d000a0001638002bdf0bb2
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739833949) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x41927be0c7c06f800707bdec7bc6f7c18f00def8300018000), (unpackWindows 6 3 5 0xaba80ab2ad0b4140028000), c86t⟩
theorem c86tll_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tll.values = true := by
  decide +kernel
theorem c86tlr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tlr.values = true := by
  decide +kernel
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24626907080) c86tll c86tlr (by decide +kernel) c86tll_closed c86tlr_closed
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 2) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 2) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739833949) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 10414637217
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3481400001c08014d0d67d66d81334359f59b403e00d67d35935c4c00035875335c0000132980f80359f4d65335400000a0d14d200000140400000000c50114d6c00d67d000000000003002051c00000c01c4c7000003004cd6c00d67d00d2050000d61d
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3e03d67d6818e04cd0000d45b0003d67d6818d335c0035904f0001567d660dcf81359f5983781334000a714c014d000008038133435906dc8f81300358d7e00f81f5983d38000500000d0e00001f5983c58014d0d641b2280f81f5983d38534800359017
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 236476604352258) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x359f59f5800d60000c0000), (unpackWindows 13 3 6 0x203e000f81335c3e04cd7133e03c000f81334014d14d20d205000140000), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 236476604352258) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 15534637217
noncomputable def c88tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c40f100c3c30c0c70f1
noncomputable def c88tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc0330c8c3ef0f833f
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c88t⟩
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tl.values = true := by
  decide +kernel
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 1) c88tr.values = true := by
  decide +kernel
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 1) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
noncomputable def c89M : Machine 4 := unpackMachine4 18094637217
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034ccdf3340f100c3c30c0c70f1
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffcc3300fc03330c33f
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
