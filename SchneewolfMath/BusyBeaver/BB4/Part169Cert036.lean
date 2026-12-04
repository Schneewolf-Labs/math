import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1490M : Machine 4 := unpackMachine4 780221397
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce7203df2a40049ef36b96d3203df2a400000f78154b6803df2a699c80f7ca90000000ca069950007bd0ce54001ef400028007ba8000000006000001ef37146d14001ef400001ef0281
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339c800755e000179b920db4c800755e025a03de9392da000755ea672001d57a9950000a1ece540002878002800050ea2a80000e0b2aa00003826d14000287800280f79c2
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0x19ce699cb6994b6804b7395532a6d1400240028000), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 2) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 844221397
noncomputable def c1491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0ccf03233c8ff20cc40f100c0cf00f303cd
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1491t⟩
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 1) c1491t.values = true := by
  decide +kernel
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 1036221397
noncomputable def c1492tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca069950007bd0ce54001ef400555e6dbe8000a001eea29450007bd0000000006000004dc918000007bcdc50b950007bd0
noncomputable def c1492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cdb7ca92e7203df2a699c80f7ca9ce7203df2a405c80f7ca900007bc0a0400000f7815552803df2a694c80f7ca9
noncomputable def c1492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59912833) c1492tll c1492tlr
noncomputable def c1492trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb951ef3a36a654000287b3950000a1e015579bb498002cdc950ea2a80000e0b2aa0000382000a000143a9450000a1e
noncomputable def c1492trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e6e483a672001d57b39c800755e017379b557a94c800755e000a03de70b2aa00f7a4e5528001d578b9c800755e
noncomputable def c1492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733666555578) c1492trl c1492trr
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3dcf79de6ebcdb37240038000), (unpackWindows 14 3 5 0x339cd3392e734a6405caa94caa99caa995172aa51402a80028000), c1492t⟩
theorem c1492tll_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tll.values = true := by
  decide +kernel
theorem c1492tlr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tlr.values = true := by
  decide +kernel
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59912833) c1492tll c1492tlr (by decide +kernel) c1492tll_closed c1492tlr_closed
theorem c1492trl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trl.values = true := by
  decide +kernel
theorem c1492trr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trr.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733666555578) c1492trl c1492trr (by decide +kernel) c1492trl_closed c1492trr_closed
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 1100221397
noncomputable def c1493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b3f2c3c8cf23fcb03203c43cd0f3003033c0ff00cc7332
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  decide +kernel
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 1164221397
noncomputable def c1494tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400024e3281ce54001ef40aaa5e6dbe8caa979b6fa29450007bd05654001ef400001ef3714000000006000003927180000a001eea29950007bd0
noncomputable def c1494tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15954db7cd1a65536df34699c80f7ca9ce7203df2a40554db7cd1cab203df2a694c80f7ca9000003de05554a00f7ca92ab203df2a559c80f7ca9
noncomputable def c1494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32440961) c1494tll c1494tlr
noncomputable def c1494trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x554dc9a1e2aa979bb49a9450000a1ea654000287b3950000a1e00013724e08002800050e01540000e0a8aa0000382caa80000e08002b92750e
noncomputable def c1494trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32acde6d55e000179b920e99c800755ece72001d578aacde6d55e5528001d57a94c800755e55347bcdae800280f79c2caa803de93959c800755e
noncomputable def c1494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483138349622) c1494trl c1494trr
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544771689681) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1ee7bcef375e6d9b92e49c0038000), (unpackWindows 16 3 5 0xce734ce559cd299cab2556554a65542aa99caa9952b2aa51402a80028000), c1494t⟩
theorem c1494tll_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tll.values = true := by
  decide +kernel
theorem c1494tlr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tlr.values = true := by
  decide +kernel
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32440961) c1494tll c1494tlr (by decide +kernel) c1494tll_closed c1494tlr_closed
theorem c1494trl_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494trl.values = true := by
  decide +kernel
theorem c1494trr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494trr.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483138349622) c1494trl c1494trr (by decide +kernel) c1494trl_closed c1494trr_closed
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 2) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544771689681) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 1228221397
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203c43cdc0c83cc00c0cf03fc0331
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc33303ccc0e33cb3f23fc8f0e
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 1292221497
noncomputable def c1496tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3f0001d3b3ea50007dd85754001f763bd50007dd8000a001f6a309f8007da80000000060309c000018000007dd5e51efc00fb9c0
noncomputable def c1496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1fb833f855de80fbea9ef7a03efaa5f848003fe103f07dc1895ff500fbea90000000ca040001f70281000003ee057eae80fbea9
noncomputable def c1496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128697340) c1496tll c1496tlr
noncomputable def c1496trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef540002c7b09f800050efa940002c795d50000b1e52ac0000e0baab00003827e1203ee1f405500003824fd40000e08002800050e
noncomputable def c1496trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x780fbc57ef7a001d5b9f848000c1f03de7dc315feae800756e000a03eeb09eff80fb54e7fd4001d5b95de800756e
noncomputable def c1496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68618226354) c1496trl c1496trr
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66470756321) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f67dc00038000), (unpackWindows 15 3 5 0xf7ff09ff7bd577bf5740fc01ef001effabbd52baafa94fc240028000), c1496t⟩
theorem c1496tll_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tll.values = true := by
  decide +kernel
theorem c1496tlr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tlr.values = true := by
  decide +kernel
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128697340) c1496tll c1496tlr (by decide +kernel) c1496tll_closed c1496tlr_closed
theorem c1496trl_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496trl.values = true := by
  decide +kernel
theorem c1496trr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496trr.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68618226354) c1496trl c1496trr (by decide +kernel) c1496trl_closed c1496trr_closed
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 2) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66470756321) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 14092221497
noncomputable def c1497tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xfbe9939e8000a001f2a00fb80074e403ee3d327a0000335579400000000602e9b800018000007cd5e500004f55794
noncomputable def c1497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a6698f400000f981503ee01e98940004f4c28103ef39ce7a000000032810000cd30a040001f30281
noncomputable def c1497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67564419560) c1497tll c1497tlr
noncomputable def c1497trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa0001438007ce73d5d01540000e08007e993d5d000139e98f5f748003d5d001e3d33574007b273d5d
noncomputable def c1497trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f39eaf5c007e99abd7001ec9eaf5df748000b9f000ac9eaac8002ce7aab2000a03e6b0800780f9bd7
noncomputable def c1497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781822642) c1497trl c1497trr
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52930109) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9cf4c9eb4cd007a01f339cd939e9931e98001c0018000), (unpackWindows 5 3 5 0x1f7001efba40028000), c1497t⟩
theorem c1497tll_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tll.values = true := by
  decide +kernel
theorem c1497tlr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tlr.values = true := by
  decide +kernel
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67564419560) c1497tll c1497tlr (by decide +kernel) c1497tll_closed c1497tlr_closed
theorem c1497trl_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497trl.values = true := by
  decide +kernel
theorem c1497trr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497trr.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781822642) c1497trl c1497trr (by decide +kernel) c1497trl_closed c1497trr_closed
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 2) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52930109) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 76221597
noncomputable def c1498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc833103c40fc00c0cf00ff03cd
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  decide +kernel
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 140221597
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383c3c0c8cf23fc80f103343fc00c0cf00cc43cd
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 204221597
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3400323cfc403f10cfc7f3f103cc430f003ff0c0f0000c000f0f03c000f1
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f380fc3fc33830ce3c33803ce0c038c00ef00383ff2300c833f20003800ce
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 396221597
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3433103c4ff000c033033c03fc
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0e3c3b3f2cccb0f233c8ff2
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 460221597
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0f0f03233c8ff20cc40f100c0cf00ff03cd
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 524221597
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca069950007bd0ce54001ef400554dfbbd0000a001eea19450007bd0000000006000003d0718000007bcde50b950007bd0
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1540000e0a99c80f7ca9ce7203df2a4002bf77ca9017203df2a594c80f7ca900007bc0a0400000f7815a32803df2a4b9c80f7ca9
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34484865) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcaa87bcd8fb3950000a1e015537a2878aaa5e6fda2000af41d4399450000a1ecaa80000e080004de8382000a000143a9950000a1e
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e6f403ce72001d57805ccdfb55e2e5579be9b8b9c800755e551803de93a8ca000755e6532001d57a99c800755e
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672102850) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9bf603dcf79de6f9bd0f41c0038000), (unpackWindows 15 3 5 0x19ce699c9739653202e68ca655455199caa995172a651402a80028000), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34484865) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672102850) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 588221597
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333203c43cdc0c83fc00c0cf03fc0331
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0030c0cc0e33cb3f23fc8f0e
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 780221597
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd0f3433103c430d03f03fc00c0cf03fc0031
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e0fcf3f23fc8c0e3ccb0f2c0c8c32ccc8cf2
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 844221597
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce7203df2a40550000382653203df2a400000f78154b2803df2a699c80f7ca90000000ca069950007bd0ce54001ef400028007ba8000000006000001ef37946514001ef400001ef0281
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x339c800755e000179bd20d94c800755e025803de9392ca000755ea672001d57b3950000a1e00127bcd8f99450000a1ecaa80000e08002800050ea654000287800280f79c2
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ee7bcc0038000), (unpackWindows 11 3 5 0x19ce699cb2994b2804b3395532a651400240028000), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 1036221597
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0a99c80f7ca9ce7203df2a74ca00f7ca900007bc0a0400000f7815653203df2a40000003281a654001ef433950007bd0000a001eea00000000180000137a46000001ef37946514001ef400003d23281
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5e6f483a672001d57b39c800755ed328001d57800280f79c2569803de93994c800755e015579bf49a9950000a1ece540002878002cde950ecaa80000e08002800050e65140002878aad1ef363e
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7b9ef3bcdf37a40038000), (unpackWindows 12 3 5 0x2ab59ce699cb299d328ad33395532a651402a80028000), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 2) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 1100221597
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x550000382a67203df2a739c80f7ca9d32803df2a40001ef0281000003de05594c80f7ca90000000ca069950007bd0ce54001ef400028007ba8000000006000001ef37946514001ef400004de9281
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce72001d5780005e6f4836532001d578ba600f7a4ed328001d57a99c800755e01747bcd8fb3950000a1e000b79bf4999450000a1ecaa80000e08002800050ea654000287800280f79c2
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de779bc0038000), (unpackWindows 11 3 5 0x2eb39cd3396533a650ba6672aa654ca280028000), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 2) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 1164221597
noncomputable def c1509tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca069950007bd0ce54001ef400028007ba8000000006000003d2718000007bcde519450007bd0
noncomputable def c1509tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa2a80000e0b39c80f7ca901540000e0994c80f7ca900007bc0a0400000f7815d32803df2a699c80f7ca9
noncomputable def c1509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38679169) c1509tll c1509tlr
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x179bd20e99c800755ece72001d57b4ca000755e000a03de70a9a600f7a4e6532001d578aaa5e6fd26ce5400028780554de9a1e651400028780004de9382000a0001438002bd2750ea654000287954d1ef363e
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481607865218) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3dcf79de6f9bd2f49c0038000), (unpackWindows 13 3 5 0x2a9ace734ce594ce9942aa94d33395532a651402a80028000), c1509t⟩
theorem c1509tll_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tll.values = true := by
  decide +kernel
theorem c1509tlr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tlr.values = true := by
  decide +kernel
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38679169) c1509tll c1509tlr (by decide +kernel) c1509tll_closed c1509tlr_closed
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 2) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481607865218) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 1228221597
noncomputable def c1510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e0fcf03233c8ff20cc40f100c0cf00ff03cd
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  decide +kernel
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 12229217
noncomputable def c1511tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328174d0001e2e273400078b8015078b62e10e400078b8000000006000004547180000a001e280b3400078b8
noncomputable def c1511tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb16c6685d3980f19a19ce603c66850e980f19a1000003c545668700f19a1016603c6684b3980f19a1
noncomputable def c1511tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 42873473) c1511tll c1511tlr
noncomputable def c1511trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cd00001c790e4000071e74d00001c78002800040e721c0000e0a6870000382000078a8e08002c54740e
noncomputable def c1511trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16678b5119d3980074469ce6001d1190e980074462a1c03c5aa8b3400f17369a1c001d118b398007446
noncomputable def c1511tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22580209438) c1511trl c1511trr
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x789e2d3c55151c0038000), (unpackWindows 13 3 5 0x4e7374e659cd0e980b39a1d39a1d341668439002a00028000), c1511t⟩
theorem c1511tll_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tll.values = true := by
  decide +kernel
theorem c1511tlr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tlr.values = true := by
  decide +kernel
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 42873473) c1511tll c1511tlr (by decide +kernel) c1511tll_closed c1511tlr_closed
theorem c1511trl_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trl.values = true := by
  decide +kernel
theorem c1511trr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511trr.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22580209438) c1511trl c1511trr (by decide +kernel) c1511trl_closed c1511trr_closed
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 2) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 76237217
noncomputable def c1512tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc03c403f1f0fc303f030fc000f1cc3c3c0f00c3c300f0000c000f0303c003f0
noncomputable def c1512tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffc7fff10ffc4cff1f3fc73ff103fc4f3f1fcfc433f130fc7c3f1ccfc70ff1
noncomputable def c1512tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c1512tll c1512tlr
noncomputable def c1512trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33b30ce3033bc00e0c03bc0cec003b0032300cbc3cdc0f34c3cd000c8c00e
noncomputable def c1512trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff03ffc0c3f0333c0fcf03cfc0ff3ce03c0f33cefc33833ce3cf3b0f03
noncomputable def c1512tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1512trl c1512trr
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1512t⟩
theorem c1512tll_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tll.values = true := by
  decide +kernel
theorem c1512tlr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tlr.values = true := by
  decide +kernel
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c1512tll c1512tlr (by decide +kernel) c1512tll_closed c1512tlr_closed
theorem c1512trl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trl.values = true := by
  decide +kernel
theorem c1512trr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512trr.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1512trl c1512trr (by decide +kernel) c1512trl_closed c1512trr_closed
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 140237217
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f100fc433f13cfc430f0000c0c0f0f03c000f1
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030c338f0cefc33bc00ec00c8c03230038300e
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 2) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 204237217
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xad6a03ceaa40550000382542a03ceaa400000f36152aa003ceaa615a80f3aa90000000ca0615500079c0ad54001e70000280079a8000000006000001e6fba05414001e7000004df7281
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29e6f55e000079b100e15a800754e2aa0001d53950a800754ead6a001d53ab55000081e001003cdec9505000081eaaa00000e08002800050e8554000207805500f383e
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244120413058) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1e679bc0038000), (unpackWindows 10 3 5 0x2b5ac2b5542a5542b5542aa541402a80028000), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 2) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244120413058) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 2828237217
noncomputable def c1515t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30033c300e0000c0f030003403cd000c030f0003c4c032
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1515t⟩
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 2) c1515t.values = true := by
  decide +kernel
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 7948237217
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f20f37032ccc8ff000c033033c00f1
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c33038f0e0c0c3c3
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 10508237217
noncomputable def c1517tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcde4a06ea90007ac8015403f6b2000000032812dd4001eb215750007ac8000000006000001d9bca0000a001eaa2f750007ac8
noncomputable def c1517tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7500f5bc9000a7ed6ea4b7500f5bc955d403d6f2557b80f5ba9016e03d6ea6eab80f5ba92dee03d6ea6f7b80f5ba9
noncomputable def c1517tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1005333) c1517tll c1517tlr
noncomputable def c1517trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eab8007556baa40002478aa90007eb2001003b3709575000091ebaa40000e095290000382000a000143af75000091e
noncomputable def c1517trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8800076572dd4001e5d80001eae403001003d60ec0029d9b56655ee001d55af7b8007556016e03f555805500ec96e
noncomputable def c1517tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066052950) c1517trl c1517trr
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x7e9d9b01ea03b00038000), (unpackWindows 13 3 5 0x5ef755ee5bdeeab80b7baa57ba957516ea015400200028000), c1517t⟩
theorem c1517tll_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tll.values = true := by
  decide +kernel
theorem c1517tlr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tlr.values = true := by
  decide +kernel
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1005333) c1517tll c1517tlr (by decide +kernel) c1517tll_closed c1517tlr_closed
theorem c1517trl_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trl.values = true := by
  decide +kernel
theorem c1517trr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517trr.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066052950) c1517trl c1517trr (by decide +kernel) c1517trl_closed c1517trr_closed
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 2) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 16908237217
noncomputable def c1518t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0c0380f0300f0c03cd000c030f0003c4c032
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1518t⟩
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  decide +kernel
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 20748237217
noncomputable def c1519tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc403f1c0fc400f130fc3c3f0c03c403f00c3c330f0303c00030003c300f0f03c303f0
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd00f3703cd3ffc43ff1cffc7fff133fc40ff1c3fc4f3f10cfc733f1fcfc7cff1
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1519tll c1519tlr
noncomputable def c1519trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cefc33833cecc33bc0ce0c338f0ce0c038c00ef0038c032000cb0032c0038c0ce
noncomputable def c1519trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fff0f0c00ffc0f0fff0300f0cc3c3cfc0fcf030fc0f0f03fcf380f0333c0cff03
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1519t⟩
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tll.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlr.values = true := by
  decide +kernel
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trl.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trr.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 23308237217
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2ea900003822aa403d6fc4055000038295ee03d6ea400000f571554ae03d6ea6f7b80f5ba90000000ca06f750007ac854b8001eb200028007aa8000000006000001dbbca095d4001eb200003779281
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1003d60ec08800076d7015403b65baf7b8007556000a76ed5980001eae40354ae001d558aa90007e36001003b770af75000091e000a000143a575000091e54b8000247a57b8007556
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2596576166786) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1dbb01ea03b40038000), (unpackWindows 11 3 5 0xa972f7bcaf754ae554af754aea015400200028000), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2596576166786) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 396237217
noncomputable def c1521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38303c3cb3f230383cdc0c8ff000c0cf003c7332
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1521t⟩
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  decide +kernel
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 460237237
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bd80f9da96ab603e76a55bd80f9da9000003e6054000000328100019820a05cd500f9da9ded4001f361aa50007cd856d4001f3600028007ca800000000600000661d71403a803e67000071f30a74
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xdef6001d5980001f304036ab6001d5980e680f954e7354001d5995bd8007566ded40002c79aa50000b1e56d40002c7b6ab000038201540000e094ab0000382000a00014380029f30ea2
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1911764689) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f27cc00038000), (unpackWindows 11 3 5 0x1bded5bdb55b001c07377b52b6a7354d5280028000), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1911764689) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 460237257
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c400d0c340cc00c0cf03fc0031
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033038f0e000f0f230cb3323ccb3f2
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 460237277
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540000e0b39c80f7ca9000179ddae554c80f7ca9000003de055aaa00f7ca9a67203df2a40000003281ce54001ef400071ef3bd05514001ef4000000001800001786dc500028007ba8a654001ef400005e08281
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef0403001a7bcd5780071ef0a6ea672001d579aaa000755e5532001d57b39c800755e03a803de70b3950000a1e000a7bc36895450000a1ecaa80000e08002800050ea65400028780d500f7a4e
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf73de67bc00038000), (unpackWindows 12 3 5 0xce734ce554cb554001c0037395532a551406a80028000), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 460237337
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3403103c4ff000c033033c00cc
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0e3c3b0f230cb3323ccb3f2
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 460237357
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c833103c43cd03303cc00c0cf03fc0031
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fc8c0e3c38cf2ccc8f32c3cb3f2
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 460237377
noncomputable def c1527tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810000e38ca04055436dbd0a654001ef433950007bd0caa87bcef415450007bd02e54001ef400005e1b714000000006000006dc7180000a001eea15950007bd0
noncomputable def c1527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e5579df3455955e77cd1a67203df2a739c80f7ca9000bb6df2a554c80f7ca92e7203df2a405c80f7ca9000003de0572aa00f7ca9cab203df2a559c80f7ca9
noncomputable def c1527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98599553) c1527tll c1527tlr
noncomputable def c1527trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x29ef0da22e55786e8db3950000a1e5514000287a9950000a1e01550dba878000436e382000a000143a8aa0000382ce5579df3440550000382caa80000e08002edc750e
noncomputable def c1527trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcaa87bc29b80001ef0403ce72001d57805cc36d55ecab27bcd578b9c800755e5672001d57b2aa000755e552803de70959500f7a4e5532001d57a99c800755e
noncomputable def c1527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732927473338) c1527trl c1527trr
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2857594485969) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e1b01ee7bccf78436e86dbb71c0038000), (unpackWindows 16 3 5 0xce734ce559c97395533956405ce554ce554ca9595172a551402a80028000), c1527t⟩
theorem c1527tll_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tll.values = true := by
  decide +kernel
theorem c1527tlr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tlr.values = true := by
  decide +kernel
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98599553) c1527tll c1527tlr (by decide +kernel) c1527tll_closed c1527tlr_closed
theorem c1527trl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527trl.values = true := by
  decide +kernel
theorem c1527trr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527trr.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732927473338) c1527trl c1527trr (by decide +kernel) c1527trl_closed c1527trr_closed
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2857594485969) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 460237397
noncomputable def c1528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c3b0f2ccc8f32cfcb03203c43cd033003033c0ff000c4c32
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1528t⟩
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  decide +kernel
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 460237477
noncomputable def c1529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c3b0f2ccc8f32cfcb03203c43cd03f003033c0ff000c4c32
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1529t⟩
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  decide +kernel
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 460237537
noncomputable def c1530tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca069950007bd0ce54001ef40aa61ef3bd0000a001eea15450007bd000000000600000436f1800001786de515950007bd0
noncomputable def c1530tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555e77cb1567203df2a699c80f7ca9ce7203df2a4aac80f7ca900017820a0400000f7815caa803df2a554c80f7ca9
noncomputable def c1530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115225217) c1530tll c1530tlr
noncomputable def c1530trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555e1b63ea654000287b3950000a1e000a7bc3688002c36f50ea2a80000e0b2aa0000382000a00014395450000a1e
noncomputable def c1530trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef0403ce72001d578aac9ef355e2a987bc29b959c800755e565403de93b2aa000755e5532001d57a99c800755e
noncomputable def c1530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428614511042) c1530trl c1530trr
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1786c07b9ef33de10dbc0038000), (unpackWindows 14 3 5 0x339cd3395672aa64aace5542a999caa9952b2a551402a80028000), c1530t⟩
theorem c1530tll_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tll.values = true := by
  decide +kernel
theorem c1530tlr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tlr.values = true := by
  decide +kernel
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115225217) c1530tll c1530tlr (by decide +kernel) c1530tll_closed c1530tlr_closed
theorem c1530trl_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trl.values = true := by
  decide +kernel
theorem c1530trr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530trr.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428614511042) c1530trl c1530trr (by decide +kernel) c1530trl_closed c1530trr_closed
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 2) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 460237557
noncomputable def c1531tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281a654001ef433950007bd001587bcef415450007bd0000000006000005e1b794000a001eea0b950007bd0
noncomputable def c1531tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2de77cb12e7203df2a699c80f7ca9ce7203df2a405c80f7ca900010dbca0400000f7815caa803df2a554c80f7ca9
noncomputable def c1531tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98599553) c1531tll c1531tlr
noncomputable def c1531trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaca00f79c2ce5400028780029ef0da2000b786d8f95450000a1ea2a80000e0b2aa0000382000a000143a9950000a1e
noncomputable def c1531trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bc100c05c9ef355e01587bc29ba99c800755ecaa8001d57954c800755e2e72001d57b39c800755e
noncomputable def c1531tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795912141390) c1531trl c1531trr
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014658) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f0d80f73de67bc00038000), (unpackWindows 13 3 5 0x6739a6725ce554c80b9caa802b3395532a2e54aa280028000), c1531t⟩
theorem c1531tll_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tll.values = true := by
  decide +kernel
theorem c1531tlr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tlr.values = true := by
  decide +kernel
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98599553) c1531tll c1531tlr (by decide +kernel) c1531tll_closed c1531tlr_closed
theorem c1531trl_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531trl.values = true := by
  decide +kernel
theorem c1531trr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531trr.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795912141390) c1531trl c1531trr (by decide +kernel) c1531trl_closed c1531trr_closed
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 2) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014658) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 460237577
noncomputable def c1532tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf38ca073950007bd055187bcef400000003281000a001eea15450007bd0000000006000006de71800001786de529950007bd0
noncomputable def c1532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382ce7203df2a4aaa5e77cb1caa979df2c554c80f7ca9000003de054aaa00f7ca9caa803df2a699c80f7ca9
noncomputable def c1532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98599553) c1532tll c1532tlr
noncomputable def c1532trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x29ef0da2a654000287b3950000a1e01550dbe878002ede750ecaa80000e08000436f382000a00014395450000a1e
noncomputable def c1532trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef0403ce72001d57954c9ef355e55187bc29b954c800755ea32803de70a99500f7a4ecaa8001d57a99c800755e
noncomputable def c1532tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732927473214) c1532trl c1532trr
noncomputable def c1532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2794413097858) c1532tl c1532tr
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc3603dcf799ef086dfb79c0038000), (unpackWindows 12 3 5 0xce734ce554ce5542aa8aa33395532a551402a80028000), c1532t⟩
theorem c1532tll_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tll.values = true := by
  decide +kernel
theorem c1532tlr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tlr.values = true := by
  decide +kernel
theorem c1532tl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98599553) c1532tll c1532tlr (by decide +kernel) c1532tll_closed c1532tlr_closed
theorem c1532trl_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trl.values = true := by
  decide +kernel
theorem c1532trr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532trr.values = true := by
  decide +kernel
theorem c1532tr_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732927473214) c1532trl c1532trr (by decide +kernel) c1532trl_closed c1532trr_closed
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 2) c1532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2794413097858) c1532tl c1532tr (by decide +kernel) c1532tl_closed c1532tr_closed
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 460237597
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c833103c43cd03f03fc00c0cf03fc0031
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc0e3c3830333cb3f2ccc8f32c3c8ff2
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
