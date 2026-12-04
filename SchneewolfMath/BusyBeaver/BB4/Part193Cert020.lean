import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c1799M : Machine 4 := unpackMachine4 14107503297
noncomputable def c1799tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4d45d97cd21d172130000d47c1d05c37cd21d135170df348741d05d97cd21d0000735d650140001c37cd75a1350b000003000000000000c00740b000003000001c00034050000765f35d68
noncomputable def c1799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x74177cd7593d4d45df35d64f400007cd7591d0074000037cb484d40000df2d5173d97cd760000000000c5014173c37cd760145cf0df35d804173d97cd7600000035d64501
noncomputable def c1799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 406901809894524) c1799tll c1799tlr
noncomputable def c1799trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x1d05df3603c8935177cd80f2200001f35a1c0800000df35a1e0000197cd687884d435d65f5d0000000c51c0972137597cd510001dd65f350572130037cd5100740d7597d74000075914702
noncomputable def c1799trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d07cd7576721351f35d5d9d45c80037d33741721d65f4cdd45c87597d3370074000002c3c84d400000b0f5172037cd813905c865f3604e5172197cd813905c80037d337
noncomputable def c1799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 287831762362446) c1799trl c1799trr
noncomputable def c1799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30068428097) c1799tl c1799tr
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x7597c00df7cd74d75965f3437cd0000c0000), (unpackWindows 9 3 6 0x135171d05c84d45c84c01d05172105c80001c0000), c1799t⟩
theorem c1799tll_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tll.values = true := by
  decide +kernel
theorem c1799tlr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tlr.values = true := by
  decide +kernel
theorem c1799tl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 406901809894524) c1799tll c1799tlr (by decide +kernel) c1799tll_closed c1799tlr_closed
theorem c1799trl_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trl.values = true := by
  decide +kernel
theorem c1799trr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799trr.values = true := by
  decide +kernel
theorem c1799tr_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 287831762362446) c1799trl c1799trr (by decide +kernel) c1799trl_closed c1799trr_closed
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 2) c1799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30068428097) c1799tl c1799tr (by decide +kernel) c1799tl_closed c1799tr_closed
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 14126703297
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f433f13cfc7f3f13c333f0cc000c330300c33000f1
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfffc03f0cffcf3ff3fffbfffe00fc80ffe0fff8c03f
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 14133103297
noncomputable def c1801tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8c9396ed760ee48f2db543b92bcb6d50ee4e5bb5d8000196d4600003800371400000000600ee480001808c920000600003b6a3714
noncomputable def c1801tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d19376bca501dc000f296d190003ca501dcddaf29400000032814da2ddae5923248f2db6c8c92bcb6db000036a3281
noncomputable def c1801tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1333721577828) c1801tll c1801tlr
noncomputable def c1801trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x249b0f2ddc600003cb6a780002f2da9e726c3cb77180000065382000fb5e5ae536880796c94da3b5e5b240005465382
noncomputable def c1801trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x249b6d798b7726c01e62de49b00798b7726db5e62dc07765b548f926cbcb7718077000048fb464000123ed1965bb4af
noncomputable def c1801tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965802315206) c1801trl c1801trr
noncomputable def c1801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940021433) c1801tl c1801tr
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32dded7900f396d57968f2d6ed6da8c0018000), (unpackWindows 9 3 5 0x4936726d68c936880ee8c9277240038000), c1801t⟩
theorem c1801tll_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tll.values = true := by
  decide +kernel
theorem c1801tlr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tlr.values = true := by
  decide +kernel
theorem c1801tl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1333721577828) c1801tll c1801tlr (by decide +kernel) c1801tll_closed c1801tlr_closed
theorem c1801trl_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trl.values = true := by
  decide +kernel
theorem c1801trr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801trr.values = true := by
  decide +kernel
theorem c1801tr_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965802315206) c1801trl c1801trr (by decide +kernel) c1801trl_closed c1801trr_closed
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 2) c1801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940021433) c1801tl c1801tr (by decide +kernel) c1801tl_closed c1801tr_closed
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 14139503297
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf6880795c9b464000f29400380795b90000000ca04ed68f2bb6c6b5a3caedb00770003ca56da2000e5900038f2bb543da2000e592324800018000000000600ee48000180000e000dc500768f2bb6c
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1adb00798af01ec01e62bcedb00798af01dc000123ced6e57b6da6b5b95edb6ad19000048f000f95edb68edb0f2bdc66b6c3caf7180000f2ba9e00000194e08000657538201ec3caf718076e57b6da
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1883477874121) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cac0018000), (unpackWindows 12 3 5 0x6b6c76d807b5a326da27b4407735ad3b5a03b40038000), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 2) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1883477874121) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 14081911297
noncomputable def c1803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2c0ff3f2c3f43f23fc80f1c3c4ccc00c0c30f3300fd
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1803t⟩
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  decide +kernel
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 14145919297
noncomputable def c1804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc330ccc00c0c300333ccc
noncomputable def c1804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3f0ffc300fc3c3cfc8ff2ffcb3c3
noncomputable def c1804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1804tl c1804tr
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1804t⟩
theorem c1804tl_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tl.values = true := by
  decide +kernel
theorem c1804tr_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804tr.values = true := by
  decide +kernel
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1804tl c1804tr (by decide +kernel) c1804tl_closed c1804tr_closed
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 14465919297
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf103c3030cc0f33333f0000c3303003cc33ff0
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f03f0c3fc3300fc03c3303f4cffd00fc833c3
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 2) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 14849919297
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0fc80fdc3f4cfdf3300f100c0c3033330f1
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff03f0fff3ffcfccff33fcbff20fcfff3
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 15105919297
noncomputable def c1807t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc03f20cfccc03f03f3000f1000c330300c330c0fd
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1807t⟩
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  decide +kernel
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 15169919297
noncomputable def c1808tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b0a8eed85c3baa3bb6130eeab6ed84cac2a000e170003800371400000000600ee58000180ac160000600003b669714
noncomputable def c1808tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d580eedbd57560000eeb61580003bad01dc3bb6f5400036ed99d0000000ca04000366928100003bb66740770003bad
noncomputable def c1808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2957813667932) c1808tll c1808tlr
noncomputable def c1808trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x775db3aa7000176cd20c077000058f8560000163c000006538201dcdbb6f55d5836edbd58560dbb6f540004d25382
noncomputable def c1808trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b0addb76c33baa01ddb0eb0a80776c33bab76ddb0c00380776bb856001deaddd585db7ab7856176deadc003ddb76bb
noncomputable def c1808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016487635639) c1808trl c1808trr
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291380706261) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb6e01deed9b6ed1ddad9a40018000), (unpackWindows 7 3 5 0x15854eeac2b0756003b80038000), c1808t⟩
theorem c1808tll_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tll.values = true := by
  decide +kernel
theorem c1808tlr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tlr.values = true := by
  decide +kernel
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2957813667932) c1808tll c1808tlr (by decide +kernel) c1808tll_closed c1808tlr_closed
theorem c1808trl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808trl.values = true := by
  decide +kernel
theorem c1808trr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808trr.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016487635639) c1808trl c1808trr (by decide +kernel) c1808trl_closed c1808trr_closed
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291380706261) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 15428967297
noncomputable def c1809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc338003ffcb3f23fc80cec3c4c3103c4ccc00c000cf3303f2
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  decide +kernel
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 15492967297
noncomputable def c1810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3103c70f13333ccc00c000c3030031
noncomputable def c1810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc338003c00fff20fcb3f23fc80ce
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1810t⟩
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tl.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810tr.values = true := by
  decide +kernel
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 15620967297
noncomputable def c1811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc338003ffcb3f23fc80cec3c4c3103c4ccc00c000cf3303f2
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1811t⟩
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  decide +kernel
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 15748967297
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf130c40f1c3c70cc333000c00c30300333ccc
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f3f3bfce000f0ce0f3bff2cfc8ff2033b3ce
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 15812967297
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c40f2f0c703130c40f1f333c0c333300c00c000c3030031
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003c0ffccec338cce000cff2ffc83f233cbcf2cfc80ce
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 15940967297
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff203c70f10fcbccc30c700c00c000c3333c31
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff00c03fc0fc003c00ccce033b0cef338c03
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 16132967297
noncomputable def c1815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc338033ffcb3f23fc80cec3c4c3103c4ccc00c000cf3303f2
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1815t⟩
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  decide +kernel
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 16260967297
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f1c3c7ccc00c000c3330c31
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc33f0cf0ce3fcbff20338033
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 16452967297
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc338033ffcb3f23fc80cec3c4c3103c4ccc00c000cf3303f2
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 16516967297
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c8c3103c70f1f030ccc00c000c3033ccc
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff0ce00cf0333fcbff2f3c83f2cfc80ce
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 15368175297
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33b03fffcb3f23fc80ce00340f1c3c7ccc00c0ccc30c43f2
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 15368215297
noncomputable def c1820tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c43cf1003c430f1cc3c430cc0f3300330000c0c03030cc33031
noncomputable def c1820tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f30cfcc0ce00f38c3ce033370ccdc003400cdc033403f2
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1820t⟩
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tl.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820tr.values = true := by
  decide +kernel
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 2) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 15368263297
noncomputable def c1821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33b03fffcb3f23fc80ce00f40f1c3c7ccc00c0ccc30c43f2
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1821t⟩
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  decide +kernel
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 15368295297
noncomputable def c1822tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333ff003330cc0fc33f000c00f0c3c0ff0
noncomputable def c1822tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff100f43f1cfc4ff130c40f1cf30fccff330f1
noncomputable def c1822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1822tll c1822tlr
noncomputable def c1822trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff2ffcbffd0fcb3f20ff73fd03f70fd33f4ffd
noncomputable def c1822trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3f3bfcec3383cecf3803f
noncomputable def c1822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1822trl c1822trr
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1822t⟩
theorem c1822tll_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tll.values = true := by
  decide +kernel
theorem c1822tlr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tlr.values = true := by
  decide +kernel
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1822tll c1822tlr (by decide +kernel) c1822tll_closed c1822tlr_closed
theorem c1822trl_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822trl.values = true := by
  decide +kernel
theorem c1822trr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822trr.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1822trl c1822trr (by decide +kernel) c1822trl_closed c1822trr_closed
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 1) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 15368303297
noncomputable def c1823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33b03fffcb3f23fc80ce00f40f1c3c7ccc00c0ccc30c43f2
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1823t⟩
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  decide +kernel
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 15371391297
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10337ccc00c0c303330c31
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0cec33bff20fcb3f23fc800e
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 1) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 15371399297
noncomputable def c1825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10337ccc00c0c303330c31
noncomputable def c1825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f033b0ce00ffff20fcb3f23fc800e
noncomputable def c1825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1825tl c1825tr
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1825t⟩
theorem c1825tl_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tl.values = true := by
  decide +kernel
theorem c1825tr_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825tr.values = true := by
  decide +kernel
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1825tl c1825tr (by decide +kernel) c1825tl_closed c1825tr_closed
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 15371415297
noncomputable def c1826tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1aed8e9776476da3a5dd90eed8e977646b5a3a5dd900768e977643b5a3a5dd936d68e977646bb801d2f01dc80074ba03bb801d2f039038000180000000006020838000180000e000dc536ee0074bc0
noncomputable def c1826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdb5c3a5f3c5db70e97cf13b5c3a5f3c76e580039d101dc3a5f3c5ad70e97cf1dbb83a5f304eee0e97cc16bb83a5f3079040003a1d3b960000a0400000032817720000e875ae580039d1
noncomputable def c1826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3774620464996) c1826tll c1826tlr
noncomputable def c1826trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1db6d2f96ba6b5b4be5aeb6d6d2f96ba01db4be5ae9db70073e2e000f4be5ae8ed6d2f96ba6b5c01cf8b80770005e2e3b5c01cf8b9dc8000040e77200000e0800000653823bb8000205b6d70073e2e
noncomputable def c1826trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdb5c01d177ddb700745df3b5c01d177ddb752f9df201dc000163dad700745df6b5d4be77c807752f9df23b5d4be77c9aee000384e6bb74be5aeb6edd2f96badbb8000e13b6d752f9df2
noncomputable def c1826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025913099962) c1826trl c1826trr
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3918083916674) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d2e01d00018000), (unpackWindows 20 3 5 0xdbb8d770eee6ddb6bb6776ddc83b6edb5cd6b8ed700ee76dbb6b5ad69dad01dbc8200038000), c1826t⟩
theorem c1826tll_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tll.values = true := by
  decide +kernel
theorem c1826tlr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tlr.values = true := by
  decide +kernel
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3774620464996) c1826tll c1826tlr (by decide +kernel) c1826tll_closed c1826tlr_closed
theorem c1826trl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826trl.values = true := by
  decide +kernel
theorem c1826trr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826trr.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025913099962) c1826trl c1826trr (by decide +kernel) c1826trl_closed c1826trr_closed
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3918083916674) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 15371463297
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c4c3df330c3100c0c303333c31
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec0fc0cec338cceffc800e0fcb3f23fcb00e
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 1) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 15371471297
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f103f70fdf330c3100c0c3033300f1
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30380cec33bff20fcb3f23fc800e
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 15371479297
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd00c80f1c3c40fdf330c3100c0c303333c31
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f30ff0ce333bcce003b00ecfc8ff2ffc80ce
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 15371495297
noncomputable def c1830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccc0f300ccc330ccccfc0ff000c0c300fc3ff0
noncomputable def c1830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f73f13fc7ff103c70f13f33fcc30c43f1
noncomputable def c1830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1830tll c1830tlr
noncomputable def c1830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff200383f2cfc8ff23ff7ffd33f43fdcff4032
noncomputable def c1830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3f3bfcec3383cecf3803f
noncomputable def c1830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1830trl c1830trr
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1830t⟩
theorem c1830tll_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tll.values = true := by
  decide +kernel
theorem c1830tlr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tlr.values = true := by
  decide +kernel
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1830tll c1830tlr (by decide +kernel) c1830tll_closed c1830tlr_closed
theorem c1830trl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830trl.values = true := by
  decide +kernel
theorem c1830trr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830trr.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1830trl c1830trr (by decide +kernel) c1830trl_closed c1830trr_closed
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 15371503297
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7fcc30c7ccc00c0c303330fcc
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f7ff10fc73f13fc4c3d
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x38ff2ffc83f2cff4ffd00cb3f2
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfcec3383cecf3bfce
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 15371511297
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f7ccc00c0c303330c31
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fc0cec33bff20fcb3f23fc800e
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 15374567297
noncomputable def c1833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f0338ff2ffcb0ce0fc80f1c3c7ccc00c0ccc30c73f2
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1833t⟩
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  decide +kernel
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 15380983297
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc0ccd00fc8c0cecc0c400f1000c033300c330030d
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 15380991297
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f1cf3c73f31cf0c73331003c430cc0f3303330000c00c300fcc33031
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfcc03f30f38cfce330fc0f0e3033803f2cffc40ccd00c38ccce
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 15380999297
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c433f1033c430f1cc3c43cf1cc0c430cc0f3300f30000c033300fcc000f1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfccf3f00cfccfce300fcc33f30f38c0ce00f380ccd0ffc73ff100fc80fce
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 15381015297
noncomputable def c1837tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c73031003c730f10fcc030cc000c003300ccc03ccc
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfccfce300fcc33f00fc8c0ceccfc73ff103334c3ce
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1837t⟩
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 15381031297
noncomputable def c1838tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f1cf3c730310c3303ccc003c43cf00cfc03f30000c033300c3c03ff0
noncomputable def c1838tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfccfce30338c3ce300fc033203cc803cdcffc40ccd03f3403f2
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1838t⟩
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  decide +kernel
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 15381095297
noncomputable def c1839tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x1d17603523c0001c0160352000071603523c00744580d48f000077603523c0001cd6c34850000080d6d81c0000000000c00000080d6c3000001c0003485001d280d55e2c
noncomputable def c1839tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x61d76035e0749e76025e5c00060576035e0749e15d80d780006058097970749e16025e5c0074457603520000775d80d4800745d7603520001876025e5c
noncomputable def c1839tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30431251784) c1839tlll c1839tllr
noncomputable def c1839tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x61775d8093549e5dd76024d52797005809350185c576024d5279715d8093500000580d6c74000076035b1d1d22c0000140400000000c50100000d6c31404061700580935
noncomputable def c1839tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4522c015d7605879700015d8179e5c00057604748b00575d8100749d80d3de4748b00015d8100001d80d3d84748b1603556d1d22dd80d55b5148b00015d81
noncomputable def c1839tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 32044702533) c1839tlrl c1839tlrr
noncomputable def c1839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128223930748280) c1839tll c1839tlr
noncomputable def c1839trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x31470200001b0c51c09148b75d75d8161e5dd75d7605e79775d75d8161e5c575d7605e79715d75d8179e5c015d7604748b15d75d814522c575d7604748b75d75d81
noncomputable def c1839trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x49e78015d8178745275d7602e0001e034f4528061e0057605e00748575d80b8745215d7602e00748000580b801d20057602e1d148015d80b801d275d7602e
noncomputable def c1839trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2161362690) c1839trll c1839trlr
noncomputable def c1839trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1879d7605c9d279e005817270187857605c9d279e15d817270074800002c3c01d280d6cb0f49e78575d8178061e75d7605e49e79d75d8178061e00581727
noncomputable def c1839trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x61d80d5dbc749e160357571d279d80d5d5c00181603576f1d14857602cdc01d275d80b370074801602cdc745200580b370074857602cdc745275d80b37
noncomputable def c1839trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 325036512122663) c1839trrl c1839trrr
noncomputable def c1839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 6726285221982) c1839trl c1839trr
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 430557592247681) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1d76015d80016075d74575d00576035b76034580d00014d6c30000c0000), (unpackWindows 9 3 6 0x1279e01878749e0006074520074801d10001c0000), c1839t⟩
theorem c1839tlll_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tlll.values = true := by
  decide +kernel
theorem c1839tllr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tllr.values = true := by
  decide +kernel
theorem c1839tll_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30431251784) c1839tlll c1839tllr (by decide +kernel) c1839tlll_closed c1839tllr_closed
theorem c1839tlrl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tlrl.values = true := by
  decide +kernel
theorem c1839tlrr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tlrr.values = true := by
  decide +kernel
theorem c1839tlr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 32044702533) c1839tlrl c1839tlrr (by decide +kernel) c1839tlrl_closed c1839tlrr_closed
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128223930748280) c1839tll c1839tlr (by decide +kernel) c1839tll_closed c1839tlr_closed
theorem c1839trll_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trll.values = true := by
  decide +kernel
theorem c1839trlr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trlr.values = true := by
  decide +kernel
theorem c1839trl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2161362690) c1839trll c1839trlr (by decide +kernel) c1839trll_closed c1839trlr_closed
theorem c1839trrl_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trrl.values = true := by
  decide +kernel
theorem c1839trrr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trrr.values = true := by
  decide +kernel
theorem c1839trr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 325036512122663) c1839trrl c1839trrr (by decide +kernel) c1839trrl_closed c1839trrr_closed
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 6726285221982) c1839trl c1839trr (by decide +kernel) c1839trl_closed c1839trr_closed
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 2) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 430557592247681) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 15381103297
noncomputable def c1840tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c433cc0ff3330310fcc030cc000c0333003cc03ccc
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcf73ff1cc0f7333d0cfc733f1033c73cf100fc43ff1
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1840tll c1840tlr
noncomputable def c1840trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc8cffdcfff403f2cf3f4c3fdcc3f40cfd333f733fd
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc0ff333fcc3ff300fcc33f30f380fce33f38cf3f
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1840t⟩
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tll.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlr.values = true := by
  decide +kernel
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trl.values = true := by
  decide +kernel
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 15381111297
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf1cc0c400f1cc3c430cc000c033300fcc03ccc
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f33f38c03f30cfcc0cecffc40cfd00fc8c3ce
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 15448167297
noncomputable def c1842tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x3c28f0000385c3be14000b88347be14000b8834a3e14000b88340000700003814000072e1b281400000000001808520800000180852140000081401e14000b8834
noncomputable def c1842tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7c28f2e1b285ca3def2e1b285c851ef2e1b285c3c28f2e1b285c3bdef2e1b285ca428f0000385c000ef2e1b285c01def2e1b285c7bdef2e1b285c
noncomputable def c1842tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2184244273100892) c1842tlll c1842tllr
noncomputable def c1842tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x7c28f000b86c1a429000003ba100007000b86c13c28f000b86c1000002e1b22813c29000003ba101e0b00000281a3e0b0000028100000000032817c29000003ba1
noncomputable def c1842tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa42902e1b2bd1851f02e1b2bd13c2902e1b2bd17c2902e1b2bd17bdf02e1b2bd1000f02e1b2bd101df02e1b2bd13bdf02e1b2bd1a3df02e1b2bd1
noncomputable def c1842tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2887931715618497) c1842tlrl c1842tlrr
noncomputable def c1842tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2887932488394844) c1842tll c1842tlr
noncomputable def c1842trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1e14000777c27be140170d93ea3e140170d93e852140170d93e851f000005c2e01e140170d93e00000c3645382000000170d91e000f000005c2e3be140170d93e
noncomputable def c1842trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa3defc36577c201defc36577c23bdefc36577c27bdefc36577c200007c36577c27be14000777c2a3e14000777c285214000777c2000efc36577c2
noncomputable def c1842trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1053418039244738) c1842trll c1842trlr
noncomputable def c1842trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa4290000004037be14c36577c2a3e14c36577c285214c36577c201e14c36577c23c28fc36577c27c28fc36577c2a428fc36577c23be14c36577c2
noncomputable def c1842trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7c29000005a63a3df00170da4b851f00170da4b3c29000005a633bdf00170da4b851f00000058f000f00170da4b01df00170da4b7bdf00170da4b
noncomputable def c1842trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1030792152463) c1842trrl c1842trrr
noncomputable def c1842tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2341890030925762) c1842trl c1842trr
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 414594) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 5 0xb82e1b20170d000050000300000), (unpackWindows 25 4 5 0x85214a3e147be143be1401e14a42907c2903c290851f0a3df07bdf03bdf001df0000f0a428f7c28f3c28f851efa3def7bdef3bdef01def000ef0000700000), c1842t⟩
theorem c1842tlll_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842tlll.values = true := by
  decide +kernel
theorem c1842tllr_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842tllr.values = true := by
  decide +kernel
theorem c1842tll_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2184244273100892) c1842tlll c1842tllr (by decide +kernel) c1842tlll_closed c1842tllr_closed
theorem c1842tlrl_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842tlrl.values = true := by
  decide +kernel
theorem c1842tlrr_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842tlrr.values = true := by
  decide +kernel
theorem c1842tlr_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2887931715618497) c1842tlrl c1842tlrr (by decide +kernel) c1842tlrl_closed c1842tlrr_closed
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2887932488394844) c1842tll c1842tlr (by decide +kernel) c1842tll_closed c1842tlr_closed
theorem c1842trll_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842trll.values = true := by
  decide +kernel
theorem c1842trlr_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842trlr.values = true := by
  decide +kernel
theorem c1842trl_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1053418039244738) c1842trll c1842trlr (by decide +kernel) c1842trll_closed c1842trlr_closed
theorem c1842trrl_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842trrl.values = true := by
  decide +kernel
theorem c1842trrr_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842trrr.values = true := by
  decide +kernel
theorem c1842trr_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1030792152463) c1842trrl c1842trrr (by decide +kernel) c1842trrl_closed c1842trrr_closed
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2341890030925762) c1842trl c1842trr (by decide +kernel) c1842trl_closed c1842trr_closed
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 3) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 414594) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 15832167297
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf1ccfc400f10ccc43f31cc3c43ccccc0c43f0c000c0330c0c3300331
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfccfc33330cc3c3300fcc3ce33f38c0ce033c803f203338c0c3
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 15960167297
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf2ccfc73ff1cc3c43f31003c73cf100cc43ccccc0c43f0c000c0330c0c3303331
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cfccf3f300fcc3c333f0c0c3f3030c33030fc0cc3ce303380cce33f38ccc3
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 16472167297
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f1cf3c433f1003c40f310fcc730f100cc43ccccc0c43f0c000c0330c0c3303331
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f300fcc33f30fccc0f3333cccff303f380cce30f3803f2cffc40cf230338cfce
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 15387375297
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f370f130c40f10f370cc3333cf000c0cf00333ccc
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fffc80cec3383f2cfc8f320ccb332fcc8ff2
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 15387391297
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cd3f340f1c3c43cd3333ccc00c0cf0f3c0c31
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cec0fcff2ffc80cefcc83f20ccb3323ccb3f2
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 15387431297
noncomputable def c1848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30c31f333ff03330fccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cd3f37ccdc334ccd0f34c0d3c34cf103c70f13fc40cd
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c1848tll c1848tlr
noncomputable def c1848trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3b00e3fc83f2cfcbff23cc8332ccc8c3200cb032f0cbf32
noncomputable def c1848trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03f0f3b3ceccfff0e033b30ef03830e3c3b0ce
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1848t⟩
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tll.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tlr.values = true := by
  decide +kernel
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848trl.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848trr.values = true := by
  decide +kernel
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 15387455297
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40f1c3c43fd3333ccc00c0cf0f3c0c31
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cec0fcff2ffc80cefcc83f20ccb3323ccb3f2
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 15387463297
noncomputable def c1850tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4c31f0c4fcc3333cccff30ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c1850tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdfcf40fd33f7c3dffc4c3df3c40f1c3c4cf13fc4f3d
noncomputable def c1850tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c1850tll c1850tlr
noncomputable def c1850trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbffd00cb032f0cbf32
noncomputable def c1850trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fffcecf38fcec0ffccec338ccefc3830ecc38f0e03383ce
noncomputable def c1850tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1850trl c1850trr
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1850t⟩
theorem c1850tll_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tll.values = true := by
  decide +kernel
theorem c1850tlr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tlr.values = true := by
  decide +kernel
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c1850tll c1850tlr (by decide +kernel) c1850tll_closed c1850tlr_closed
theorem c1850trl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850trl.values = true := by
  decide +kernel
theorem c1850trr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850trr.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1850trl c1850trr (by decide +kernel) c1850trl_closed c1850trr_closed
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 15387471297
noncomputable def c1851tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c4fff00c3303ccc3c3c0fcf0000c030300f0c0f3f0
noncomputable def c1851tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff73ff1003f433fdcc3c73cf1cccc73f31003c733f1
noncomputable def c1851tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212017) c1851tll c1851tlr
noncomputable def c1851trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303383c0e0cc383f0e00038300e0ccc83f3200fc80c0e
noncomputable def c1851trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfcc03f330fcc33f3cf38cfce33338fcce30f38ffce
noncomputable def c1851tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1851trl c1851trr
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1851t⟩
theorem c1851tll_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tll.values = true := by
  decide +kernel
theorem c1851tlr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tlr.values = true := by
  decide +kernel
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212017) c1851tll c1851tlr (by decide +kernel) c1851tll_closed c1851tlr_closed
theorem c1851trl_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trl.values = true := by
  decide +kernel
theorem c1851trr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851trr.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1851trl c1851trr (by decide +kernel) c1851trl_closed c1851trr_closed
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 2) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 15387495297
noncomputable def c1852tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f033c3cf00fc0f3000c0c30f0c3f30
noncomputable def c1852tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f303cccf30cccffc00ccc333ccc
noncomputable def c1852tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c1852tlll c1852tllr
noncomputable def c1852tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc70f130c4f3103c4cf1
noncomputable def c1852tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd30f4f3d03f4cfd
noncomputable def c1852tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1852tlrl c1852tlrr
noncomputable def c1852tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1852tll c1852tlr
noncomputable def c1852trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8c32fff4032c0cbc32
noncomputable def c1852trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03b00e303bff20fcb3f23fc800e
noncomputable def c1852trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1852trll c1852trlr
noncomputable def c1852trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f383cecf380cecc38f0efc3b0ce
noncomputable def c1852trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33f00ff03f0cfc0ff
noncomputable def c1852trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1852trrl c1852trrr
noncomputable def c1852tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1852trl c1852trr
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1852t⟩
theorem c1852tlll_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tlll.values = true := by
  decide +kernel
theorem c1852tllr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tllr.values = true := by
  decide +kernel
theorem c1852tll_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c1852tlll c1852tllr (by decide +kernel) c1852tlll_closed c1852tllr_closed
theorem c1852tlrl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tlrl.values = true := by
  decide +kernel
theorem c1852tlrr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tlrr.values = true := by
  decide +kernel
theorem c1852tlr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1852tlrl c1852tlrr (by decide +kernel) c1852tlrl_closed c1852tlrr_closed
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1852tll c1852tlr (by decide +kernel) c1852tll_closed c1852tlr_closed
theorem c1852trll_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trll.values = true := by
  decide +kernel
theorem c1852trlr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trlr.values = true := by
  decide +kernel
theorem c1852trl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1852trll c1852trlr (by decide +kernel) c1852trll_closed c1852trlr_closed
theorem c1852trrl_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trrl.values = true := by
  decide +kernel
theorem c1852trrr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trrr.values = true := by
  decide +kernel
theorem c1852trr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1852trrl c1852trrr (by decide +kernel) c1852trrl_closed c1852trrr_closed
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1852trl c1852trr (by decide +kernel) c1852trl_closed c1852trr_closed
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 15387503297
noncomputable def c1853tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf31ff30c31f333ff03330fccf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c1853tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f40fdc3f7cfd30f4ff1ffc43f1c3c4cf1cfc4f3d
noncomputable def c1853tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1853tll c1853tlr
noncomputable def c1853trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e003b00e3fc83f2cfcbff23cc8332ccc8c3200cb032f0cbf32
noncomputable def c1853trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fcfceff3b33f0f380cec338f0e0c3b30efc3b3ce
noncomputable def c1853tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1853trl c1853trr
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1853t⟩
theorem c1853tll_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tll.values = true := by
  decide +kernel
theorem c1853tlr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tlr.values = true := by
  decide +kernel
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1853tll c1853tlr (by decide +kernel) c1853tll_closed c1853tlr_closed
theorem c1853trl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853trl.values = true := by
  decide +kernel
theorem c1853trr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853trr.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1853trl c1853trr (by decide +kernel) c1853trl_closed c1853trr_closed
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
